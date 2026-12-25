import GelfondSarnak.PisotNumeration.CTorLegal
import GelfondSarnak.PisotNumeration.CTorLift
import GelfondSarnak.PisotNumeration.CAlgPow

/-!
# One marker trial reads the window (deterministic part of `c:window-reading`)

Paper, Lemma `c:window-reading`, proof: "If `p_{l+J₀} ∈ U₁`, then by `c:marker` the lift and
therefore the remainder at the cut `l` are forced; the following digits are the greedy digits of
this remainder." Here: if the marker occurs at depth `m` for `q` (`A^m q ∈ π(box(a, ε/2))`), the
forced remainder `r(y)` avoids the boundary strips, and `q'` is a small perturbation of `q`, then
every coding of `q'` of depth `2W` has the same window `W, …, 2W − 1`.

* `CTorCoding.castPt`, `CTorCoding.restrict'`: transport of codings;
* `ctorTor_Amul_iter_bound`: `|A^m Δ| ≤ d·C·β^m·s` for `|Δ| ≤ s`;
* `ctorTor_trial_reads`: the deterministic reading lemma.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Transport of a coding along an equality of points. -/
theorem CTorCoding.castPt {q q₂ : CTorV β} {n : ℕ} (h : q = q₂) (κ : CTorCoding β q n) :
    ∃ κ' : CTorCoding β q₂ n, κ'.lift = κ.lift ∧ κ'.word = κ.word := by
  subst h; exact ⟨κ, rfl, rfl⟩

/-- Restriction with an arbitrary splitting of the depth. -/
theorem CTorCoding.restrict' (hP : IsPisot β) {q : CTorV β} {n j k : ℕ} (h : j + k = n)
    (κ : CTorCoding β q n) :
    ∃ κ' : CTorCoding β ((ctorA β)^[j] q) k, κ'.lift = κ.liftAt j ∧ κ'.word = κ.word.drop j := by
  subst h; exact κ.restrict hP

theorem ctorTor_Amul_iter_mat (j : ℕ) (y : Fin (dimP β) → ℝ) :
    Amul^[j] y = ((calgA β ^ j).map (Int.cast : ℤ → ℝ)) *ᵥ y := by
  induction j generalizing y with
  | zero => simp [Matrix.map_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← calgA_map_mulVec, Matrix.mulVec_mulVec, pow_succ']
    congr 1
    exact (Matrix.map_mul (L := calgA β) (M := calgA β ^ j) (f := Int.castRingHom ℝ)).symm

/-- `|(A^j Δ)_i| ≤ d·C·β^j·s` for `|Δ_k| ≤ s`. -/
theorem ctorTor_Amul_iter_bound (hP : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (Δ : Fin (dimP β) → ℝ) (s : ℝ), (∀ k, |Δ k| ≤ s) →
      ∀ i, |(Amul^[j] Δ) i| ≤ dimP β * (C * β ^ j) * s := by
  obtain ⟨C, hC, hCb⟩ := calgA_pow_entry_le hP
  refine ⟨C, hC, fun j Δ s hΔ i => ?_⟩
  rw [ctorTor_Amul_iter_mat]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |((calgA β ^ j) i k : ℝ) * Δ k| ≤ ∑ _k : Fin (dimP β), C * β ^ j * s := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hCb j i k).1 (hΔ k) (abs_nonneg _)
          (mul_pos hC (pow_pos (by linarith [hP.2.1]) _)).le
    _ = dimP β * (C * β ^ j) * s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem ctorTor_iter_add_proj (m : ℕ) (q : CTorV β) (Δ : Fin (dimP β) → ℝ) :
    (ctorA β)^[m] (q + ctorProj Δ) = (ctorA β)^[m] q + ctorProj (Amul^[m] Δ) := by
  rw [← ctorA_iterate_proj]
  unfold ctorA
  rw [ctorEndo_iterate]
  exact ctorEndo_add _ _ _

/-- The forced remainder `r(y) = −phys(A^{J₀} y + c₀)` is affine in `phys y`. -/
theorem ctorTor_forced_rem (J₀ : ℕ) (c₀ : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) :
    -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) =
      -β ^ J₀ * phys β y + -phys β (fun k => (c₀ k : ℝ)) := by
  rw [phys_add, ctorTor_phys_Amul_iter]; ring

/-- Paper: c:window-reading (one trial). A marker at depth `m` for `q`, with forced remainder
off the strips of depth `n = 2W − m − J₀` and width `τ`, fixes the window `W, …, 2W−1` of every
coding of every small perturbation `q' = q + π(Δ)` of `q`. -/
theorem ctorTor_trial_reads (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ}
    (hmark : ∀ y ∈ ctorBox a ε,
      (0 < -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∧
        ∀ c ∈ caps β, 2 * -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) < c) ∧
      ∀ n : ℕ, J₀ ≤ n → ∀ κ : CTorCoding β (ctorProj y) n,
        κ.liftAt J₀ = Amul^[J₀] y + fun k => (c₀ k : ℝ))
    {W m : ℕ} (hm : m + J₀ ≤ W) {τ : ℝ} {q q' : CTorV β} {y Δ : Fin (dimP β) → ℝ}
    (hy : y ∈ ctorBox a (ε / 2)) (hqy : (ctorA β)^[m] q = ctorProj y)
    (hq' : q' = q + ctorProj Δ) (hΔ : ∀ i, |(Amul^[m] Δ) i| < ε / 2)
    (hτ : β ^ (2 * W - m - J₀) * (β ^ (J₀ + m) * |phys β Δ|) ≤ τ)
    (hbad : -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∉ ctorBadR β (2 * W - m - J₀) τ)
    (κ : CTorCoding β q' (2 * W)) :
    κ.word.drop W = ((List.range (2 * W - m - J₀)).map
      (dg β (-phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ))))).drop (W - m - J₀) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set n := 2 * W - m - J₀ with hn
  set y' := y + Amul^[m] Δ with hy'
  have hy'box : y' ∈ ctorBox a ε := by
    intro i
    have h1 := hy i
    have h2 := hΔ i
    simp only [hy', Pi.add_apply]
    calc |y i + (Amul^[m] Δ) i - a i| ≤ |y i - a i| + |(Amul^[m] Δ) i| := by
          rw [show y i + (Amul^[m] Δ) i - a i = (y i - a i) + (Amul^[m] Δ) i by ring]
          exact abs_add_le _ _
      _ < ε := by linarith
  have hqy' : (ctorA β)^[m] q' = ctorProj y' := by
    rw [hq', ctorTor_iter_add_proj, hqy, hy', ctorProj_add]
  -- restrict at `m`, move to the point `π(y')`
  obtain ⟨κ₁, hκ₁l, hκ₁w⟩ := CTorCoding.restrict' hP (j := m) (k := 2 * W - m) (by omega) κ
  obtain ⟨κ₁', hκ₁'l, hκ₁'w⟩ := CTorCoding.castPt hqy' κ₁
  have hlift := (hmark y' hy'box).2 (2 * W - m) (by omega) κ₁'
  -- restrict at `J₀`
  obtain ⟨κ₂, hκ₂l, hκ₂w⟩ := CTorCoding.restrict' hP (j := J₀) (k := n) (by omega) κ₁'
  rw [hlift] at hκ₂l
  -- the forced remainders
  set r := -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) with hr
  set r' := -phys β (Amul^[J₀] y' + fun k => (c₀ k : ℝ)) with hr'
  have hr0 : 0 < r := ((hmark y (fun i => (hy i).trans (by
    have := (abs_nonneg (y i - a i)).trans_lt (hy i); linarith))).1).1
  have hr1 : r < 1 := by
    have := ((hmark y (fun i => (hy i).trans (by
      have := (abs_nonneg (y i - a i)).trans_lt (hy i); linarith))).1).2 1 (one_mem_caps β)
    linarith
  have hdiff : r' - r = -(β ^ (J₀ + m) * phys β Δ) := by
    rw [hr, hr', ctorTor_forced_rem, ctorTor_forced_rem, hy', phys_add, ctorTor_phys_Amul_iter,
      pow_add]
    ring
  have hclose : β ^ n * |r' - r| ≤ τ := by
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (pow_pos hβ0 _)]
    exact hτ
  obtain ⟨-, hr'1, hdig, hT⟩ := ctorTor_stable hβ n hr0.le hr1 hbad hclose
  have hκ₂r : -phys β κ₂.lift = r' := by rw [hκ₂l]
  have hword := κ₂.word_eq_dg hβ0 (by rw [hκ₂r]; exact hr'1) (by rw [hκ₂r]; exact hT)
  rw [hκ₂r, hdig, hκ₂w, hκ₁'w, hκ₁w, List.drop_drop] at hword
  have hsplit : κ.word.drop W = (κ.word.drop (m + J₀)).drop (W - m - J₀) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hsplit, hword]

end GelfondSarnak.PisotNumeration
