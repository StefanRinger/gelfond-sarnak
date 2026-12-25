import GelfondSarnak.LocalLaws.OstCompareC

/-!
# (cllt:o-compare), the two sides

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions". Both sides of (cllt:o-compare) are
compared with the common main term `A^r ρ̂_X(j) T₀` resp. `A^r T₀`, where
`T₀ = ∑_{λ(k) = 0} ∏_l f̂_l(k_l)` collects the exact zeros of the digit frequencies.
The errors are explicit: the negative inputs, the smoothing errors (bounded later by
`a:readout-smoothing`), and the nonzero frequencies (bounded later by (cllt:o-momphase) and the
geometric sum).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The arc readout point `αV/d ∈ 𝕋¹`. -/
def ostYA (a : ℕ → ℕ) (d : ℕ) (V : ℝ) : UnitAddTorus (Fin 1) :=
  ostProj (fun _ : Fin 1 => alpha a * V / d)

/-- The digit readout point `P_h(V) = V b_h ∈ 𝕋²`. -/
def ostYD (a : ℕ → ℕ) (h : ℕ) (V : ℝ) : UnitAddTorus (Fin 2) := ostProj (V • bvec a h)

/-- The summand on the `V` side of (cllt:o-compare). -/
def ostTV (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j : ℕ) {r : ℕ} (i : Fin r → ℕ) (n : ℕ) :
    ℂ :=
  eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) *
    ∏ l, (ostDigit a (i l) (ostV P b n) : ℂ)

/-- The readout form of the summand. -/
def ostRV (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j : ℕ) {r : ℕ}
    (i : Fin r → ℕ) (n : ℕ) : ℂ :=
  ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
      (ostYA a (dAlpha a A) (ostV P b n)) *
    ∏ l, ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n))

/-- The smoothed readout form of the summand. -/
def ostRVK (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j K : ℕ) {r : ℕ}
    (i : Fin r → ℕ) (n : ℕ) : ℂ :=
  fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j)
      (ostYA a (dAlpha a A) (ostV P b n)) *
    ∏ l, fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))

/-- For `V ≥ 0` the summand is exactly `A^r` times its readout form. -/
theorem ost_TV_readout (hb : Bounded a A) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (b j : ℕ) {r : ℕ} (i : Fin r → ℕ) (hi : ∀ l, 1 ≤ i l) {n : ℕ} (hV : 0 ≤ ostV P b n) :
    ostTV a A P b j i n = (A : ℂ) ^ r * ostRV a A P b j₀ rS sS j i n := by
  set v := (ostV P b n).toNat with hv
  have hvV : ((v : ℕ) : ℤ) = ostV P b n := Int.toNat_of_nonneg hV
  have hvR : ((ostV P b n : ℤ) : ℝ) = (v : ℝ) := by rw [← hvV]; simp
  have hvc : (v : ℤ) ≡ intEval P (n % (ostB P * dAlpha a A)) + b [ZMOD (dAlpha a A : ℤ)] := by
    rw [hvV, ostV]
    exact (ost_intEval_mod P hPint (dAlpha a A) n).add_right _
  have hA0 : (A : ℂ) ≠ 0 := by
    have := ost_one_le_A hb; exact_mod_cast (show A ≠ 0 by omega)
  unfold ostTV ostRV
  have h1 : ostScore a (ostV P b n) = z a v := rfl
  rw [h1, ost_score_arc hb hRC j v hvc, ostYA, ostArcRd_proj hb, hvR]
  have h2 : ∀ l, (ostDigit a (i l) (ostV P b n) : ℂ) =
      A * ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) := by
    intro l
    rw [ostYD, hvR, ostDigitRd_read hb (hi l)]
    field_simp
    rfl
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hvR]
  ring

/-- Pointwise smoothing error. -/
theorem ost_RV_smooth (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j K : ℕ)
    (hK : 1 ≤ K) {r : ℕ} (i : Fin r → ℕ) (hi : ∀ l, 1 ≤ i l) (n : ℕ) :
    ‖ostRV a A P b j₀ rS sS j i n - ostRVK a A P b j₀ rS sS j K i n‖ ≤
      ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
          (ostYA a (dAlpha a A) (ostV P b n)) -
        fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
          (intEval P (n % (ostB P * dAlpha a A)) + b) j) (ostYA a (dAlpha a A) (ostV P b n))‖ +
      ∑ l, ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
        fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖ := by
  unfold ostRV ostRVK
  set g := ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
  set x := ostYA a (dAlpha a A) (ostV P b n)
  set F : Fin r → ℂ := fun l => ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n))
  set FK : Fin r → ℂ := fun l =>
    fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => (ostArcRd_norm _ _ _ _ _ _ y).le
  have hgK : ‖fejerSmooth K g x‖ ≤ 1 := norm_fejerSmooth_le hK hg1 x
  have hF : ∀ l ∈ (univ : Finset (Fin r)), ‖F l‖ ≤ 1 := fun l _ => ostDigitRd_norm_le hb (hi l) _
  have hFK : ∀ l ∈ (univ : Finset (Fin r)), ‖FK l‖ ≤ 1 :=
    fun l _ => norm_fejerSmooth_le hK (ostDigitRd_norm_le hb (hi l)) _
  have hprodF : ‖∏ l, F l‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hF
  have htel := norm_prod_sub_prod_le_pow univ F FK zero_le_one hF hFK
  rw [one_pow, one_mul] at htel
  have hsplit : g x * ∏ l, F l - fejerSmooth K g x * ∏ l, FK l =
      (g x - fejerSmooth K g x) * ∏ l, F l + fejerSmooth K g x * (∏ l, F l - ∏ l, FK l) := by ring
  change ‖g x * ∏ l, F l - fejerSmooth K g x * ∏ l, FK l‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    calc ‖g x - fejerSmooth K g x‖ * ‖∏ l, F l‖ ≤ ‖g x - fejerSmooth K g x‖ * 1 :=
          mul_le_mul_of_nonneg_left hprodF (norm_nonneg _)
      _ = _ := mul_one _
  · rw [norm_mul]
    calc ‖fejerSmooth K g x‖ * ‖∏ l, F l - ∏ l, FK l‖ ≤ 1 * ∑ l, ‖F l - FK l‖ :=
          mul_le_mul hgK htel (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- The Fejér coefficients of the arc readout of the class `c`. -/
def ostGh (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j K c : ℕ)
    (k : Fin 1 → ℤ) : ℂ :=
  (fejerWeight K k : ℂ) * mFourierCoeff (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j) k

/-- The Fejér coefficients of the digit readout at `i`. -/
def ostFh (a : ℕ → ℕ) (A i K : ℕ) (κ : Fin 2 → ℤ) : ℂ :=
  (fejerWeight K κ : ℂ) * mFourierCoeff (ostDigitRd a A i) κ

/-- The common main term `T₀ = ∑_{λ(k) = 0} ∏_l f̂_l(k_l)`. -/
def ostT0 (a : ℕ → ℕ) (A K : ℕ) {r : ℕ} (i : Fin r → ℕ) : ℂ :=
  ∑ p ∈ (Fintype.piFinset (fun _ : Fin r => torusBox K)).filter (fun p => ostLam a i p = 0),
    ∏ l, ostFh a A (i l) K (p l)

theorem ost_fh_expand (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) {K : ℕ} (hK : 1 ≤ K)
    (y : UnitAddTorus (Fin 2)) :
    fejerSmooth K (ostDigitRd a A i) y = ∑ κ ∈ torusBox K, ostFh a A i K κ * mFourier κ y :=
  fejerSmooth_expand hK (ostDigitRd_measurable i).aestronglyMeasurable
    (ostDigitRd_norm_le hb hi) y

theorem ost_gh_expand (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j c : ℕ)
    {K : ℕ} (hK : 1 ≤ K) (x : UnitAddTorus (Fin 1)) :
    fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j) x =
      ∑ k ∈ torusBox K, ostGh a A P b j₀ rS sS j K c k * mFourier k x :=
  fejerSmooth_expand hK (ostArcRd_measurable hb _ _ _ _ _ _).aestronglyMeasurable
    (fun y => (ostArcRd_norm _ _ _ _ _ _ y).le) x

theorem ost_fh_mass (hb : Bounded a A) {i : ℕ} (hi : 1 ≤ i) (K : ℕ) :
    ∑ κ ∈ torusBox K, ‖ostFh a A i K κ‖ ≤ (2 * (K : ℝ) + 1) ^ 2 := by
  have h := coeffMass_fejerSmooth_le (K := K) (ostDigitRd_norm_le hb hi)
  rw [Fintype.card_fin] at h
  exact h

theorem ost_gh_mass (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j K c : ℕ) :
    ∑ k ∈ torusBox K, ‖ostGh a A P b j₀ rS sS j K c k‖ ≤ (2 * (K : ℝ) + 1) := by
  have h := coeffMass_fejerSmooth_le (K := K)
    (fun y => (ostArcRd_norm (a := a) (dAlpha a A) j₀ rS sS (intEval P c + b) j y).le)
  rw [Fintype.card_fin, pow_one] at h
  exact h

/-- One residue class on the `V` side: the smoothed sum against its exact zeros. -/
theorem ost_V_class (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j : ℕ)
    {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (i : Fin r → ℕ) (hi : ∀ l, 1 ≤ i l) (S : Finset ℕ)
    {N : ℝ} (hN : 0 < N) {c : ℕ} {ηθ : ℝ} (hηθ0 : 0 ≤ ηθ)
    (hθ : ∀ k ∈ torusBox (ι := Fin 1) K,
      ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K),
      ¬ (k = 0 ∧ ostLam a i p = 0) →
        ‖∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))‖ / N ≤ ηθ) :
    ‖(∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
          ostRVK a A P b j₀ rS sS j K i n) / (N : ℂ) -
        ostGh a A P b j₀ rS sS j K c 0 *
          (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) / N) *
          ostT0 a A K i‖ ≤
      ηθ * ((2 * (K : ℝ) + 1) * ((2 * (K : ℝ) + 1) ^ 2) ^ r) := by
  classical
  set m := ostB P * dAlpha a A
  set Sc := S.filter (fun n => n % m = c)
  set Pset := Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K)
  set M : (Fin 1 → ℤ) → (Fin r → Fin 2 → ℤ) → ℂ := fun k p =>
    (∑ n ∈ Sc, eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))) / N
  have hexp : ∀ n ∈ Sc, ostRVK a A P b j₀ rS sS j K i n =
      ∑ k ∈ torusBox K, ∑ p ∈ Pset, ostGh a A P b j₀ rS sS j K c k *
        (∏ l, ostFh a A (i l) K (p l)) *
          eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ)) := by
    intro n hn
    have hnc : n % m = c := (Finset.mem_filter.mp hn).2
    unfold ostRVK
    rw [hnc]
    exact ost_expand_V i _ _ _ (ost_gh_expand hb P b j₀ rS sS j c hK) _ _ _
      (fun l y => ost_fh_expand hb (hi l) hK y) _ _
  have hsum : (∑ n ∈ Sc, ostRVK a A P b j₀ rS sS j K i n) / (N : ℂ) =
      ∑ k ∈ torusBox K, ∑ p ∈ Pset, ostGh a A P b j₀ rS sS j K c k *
        (∏ l, ostFh a A (i l) K (p l)) * M k p := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [M]
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsum]
  have hM₀ : ∀ p ∈ Pset, ostLam a i p = 0 → M 0 p = ((Sc.card : ℂ) / N) := by
    intro p _ hp
    simp only [M, hp, Pi.zero_apply, Int.cast_zero, zero_mul, zero_div, add_zero]
    have h0 : eR 0 = 1 := by unfold eR; simp
    simp [h0]
  have hη : ∀ k ∈ torusBox K, ∀ p ∈ Pset, ¬ (k = 0 ∧ ostLam a i p = 0) → ‖M k p‖ ≤ ηθ := by
    intro k hk p hp hne
    simp only [M, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    exact hθ k hk p hp hne
  have := ost_split_main (torusBox K) Pset 0 (zero_mem_torusBox K) (ostGh a A P b j₀ rS sS j K c)
    (fun p => ∏ l, ostFh a A (i l) K (p l)) M (fun p => ostLam a i p = 0) _ hM₀ hηθ0 hη
  refine this.trans ?_
  apply mul_le_mul_of_nonneg_left _ hηθ0
  exact mul_le_mul (ost_gh_mass P b j₀ rS sS j K c)
    (ost_mass_digits _ _ fun l => ost_fh_mass hb (hi l) K) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity)

end GelfondSarnak.LocalLaws
