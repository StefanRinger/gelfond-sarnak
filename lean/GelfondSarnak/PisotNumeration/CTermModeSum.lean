import GelfondSarnak.PisotNumeration.CTermDyadic
import GelfondSarnak.PisotNumeration.CAlgNorm
import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.Pisot.ParamCount

/-!
# One nonconstant mode of the common torus

Paper, Lemma `c:table-modes` (proof): "a nonconstant mode has a nonzero row `k_{l₀}` …
its leading coefficient is `k_{l₀}·α/T` (plus the class character when `l₀ = 0`); by the
Liouville bound of `c:row-independence` it lies on minor arcs".

For a nonzero frequency `k` on `(𝕋^{d−1})^s` with entries at most `L`, and any additive
character `a/T`, the weighted sum `∑_{n ∈ [lower, upper]} w(n) e(k·t(n) + an/T)` (with
`t(n) = cTermParam β s T n`) is `O(X^{1−c₀}(1 + log 2X)^A)` as soon as `TL^{d−1} ≤ X^{1/8}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Polynomial Finset

/-- The conclusion of `cterm_dyadic_minor` for fixed constants. -/
def CTermDyBound (D : ℕ) (K c : ℝ) (A : ℕ) : Prop :=
  ∀ (X Y0 R γ : ℝ) (dd : ℕ), 3 ≤ Y0 → Y0 ≤ X →
      2 ≤ R → R ≤ Y0 → 0 < γ → R ^ (dd + 1) < γ * Y0 →
      ∀ Q : ℝ[X], Q.natDegree ≤ D →
      (∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
        γ / (q : ℝ) ^ dd ≤ |Q.coeff D - (num : ℝ) / (q : ℝ)|) →
      ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * e (Q.eval (n : ℝ))‖ ≤
          (Y0 + 1) * (1 + Real.log (2 * X)) +
            2 * (1 + Real.log (2 * X)) * (K * X * (1 + Real.log (2 * X)) ^ A *
              (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)))

theorem cterm_dyBound_mono {D : ℕ} {K c K₁ c₁ : ℝ} {A A₁ : ℕ} (h : CTermDyBound D K c A)
    (hK : K ≤ K₁) (hK0 : 0 ≤ K) (hc₁ : c₁ ≤ c) (hA : A ≤ A₁) : CTermDyBound D K₁ c₁ A₁ := by
  intro X Y0 R γ dd hY0 hY0X hR hRY0 hγ hRγ Q hQ hgap weight lower upper hup
  refine (h X Y0 R γ dd hY0 hY0X hR hRY0 hγ hRγ Q hQ hgap weight lower upper hup).trans ?_
  have hX : 0 ≤ X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  have h1 : (1 + Real.log (2 * X)) ^ A ≤ (1 + Real.log (2 * X)) ^ A₁ := pow_le_pow_right₀ hL1 hA
  have h2 : R ^ (-c) ≤ R ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : 0 ≤ Y0 ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ R ^ (-c) := Real.rpow_nonneg (by linarith) _
  have hK1 : 0 ≤ K₁ := hK0.trans hK
  gcongr

theorem cterm_dyadic_minor_unif (s : ℕ) :
    ∃ (K c : ℝ) (A : ℕ), 0 < K ∧ 0 < c ∧ ∀ D, 1 ≤ D → D ≤ s → CTermDyBound D K c A := by
  induction s with
  | zero => exact ⟨1, 1, 0, one_pos, one_pos, fun D h1 h2 => by omega⟩
  | succ s ih =>
    obtain ⟨K, c, A, hK, hc, h⟩ := ih
    obtain ⟨K', c', A', hK', hc', h'⟩ := cterm_dyadic_minor (s + 1) (by omega)
    refine ⟨max K K', min c c', max A A', lt_max_of_lt_left hK, lt_min hc hc', ?_⟩
    intro D hD1 hD2
    rcases Nat.lt_or_ge D (s + 1) with hlt | hge
    · exact cterm_dyBound_mono (h D hD1 (by omega)) (le_max_left _ _) hK.le (min_le_left _ _)
        (le_max_left _ _)
    · have hD : D = s + 1 := by omega
      subst hD
      exact cterm_dyBound_mono (fun X Y0 R γ => h' (X := X) (Y0 := Y0) (R := R) (γ := γ))
        (le_max_right _ _) hK'.le (min_le_right _ _) (le_max_right _ _)

theorem cterm_ePhase_eq_e (x : ℝ) : ePhase x = e x := by
  rw [e_eq_exp, ePhase]
  congr 1
  push_cast
  ring

variable {β : ℝ}

/-- The phase polynomial of a mode `k` with the class character `a/T`. -/
def ctermModePoly (β : ℝ) (s : ℕ) (d : ℕ) (T : ℕ) (k : Fin s × Fin d → ℤ) (a : ℕ) : ℝ[X] :=
  (∑ i : Fin s × Fin d, monomial ((i.1 : ℕ) + 1) ((k i : ℝ) * β ^ ((i.2 : ℕ) + 1) / T)) +
    monomial 1 ((a : ℝ) / T)

theorem cterm_modePoly_eval (s d T : ℕ) (k : Fin s × Fin d → ℤ) (a : ℕ) (n : ℕ) :
    e (∑ i, (k i : ℝ) * Int.fract (β ^ ((i.2 : ℕ) + 1) * (n : ℝ) ^ ((i.1 : ℕ) + 1) / T) +
        (a : ℝ) / T * n) = e ((ctermModePoly β s d T k a).eval (n : ℝ)) := by
  have hz : ∑ i, (k i : ℝ) * Int.fract (β ^ ((i.2 : ℕ) + 1) * (n : ℝ) ^ ((i.1 : ℕ) + 1) / T) =
      (∑ i : Fin s × Fin d, (k i : ℝ) * β ^ ((i.2 : ℕ) + 1) / T * (n : ℝ) ^ ((i.1 : ℕ) + 1)) -
        ((∑ i, k i * ⌊β ^ ((i.2 : ℕ) + 1) * (n : ℝ) ^ ((i.1 : ℕ) + 1) / T⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.fract]
    ring
  rw [hz, sub_add_eq_add_sub, e_sub_int]
  congr 1
  simp only [ctermModePoly, eval_add, eval_finsetSum, eval_monomial, pow_one]

theorem cterm_modePoly_natDegree (s d T : ℕ) (k : Fin s × Fin d → ℤ) (a : ℕ) (l0 : Fin s)
    (hk : ∀ i : Fin s × Fin d, l0 < i.1 → k i = 0) :
    (ctermModePoly β s d T k a).natDegree ≤ (l0 : ℕ) + 1 := by
  unfold ctermModePoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : l0 < i.1
  · rw [hk i hi]; simp
  · push Not at hi
    refine (natDegree_monomial_le _).trans ?_
    have : (i.1 : ℕ) ≤ l0 := hi
    omega

theorem cterm_modePoly_coeff (s d T : ℕ) (k : Fin s × Fin d → ℤ) (a : ℕ) (l0 : Fin s) :
    (ctermModePoly β s d T k a).coeff ((l0 : ℕ) + 1) =
      (∑ p : Fin d, (k (l0, p) : ℝ) * β ^ ((p : ℕ) + 1)) / T +
        (if (l0 : ℕ) = 0 then (a : ℝ) / T else 0) := by
  unfold ctermModePoly
  rw [coeff_add, finsetSum_coeff, coeff_monomial]
  congr 1
  · simp only [coeff_monomial, add_left_inj, Fin.val_inj]
    rw [Fintype.sum_prod_type, Finset.sum_div]
    rw [Finset.sum_eq_single l0]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  · by_cases h : (l0 : ℕ) = 0
    · simp only [h, ite_true]
    · rw [ite_eq_right_iff.2 (fun h' => by omega), ite_eq_right_iff.2 (fun h' => absurd h' h)]

/-- The trivial bound on an initial interval. -/
theorem cterm_trivial_Icc {X : ℝ} (hX : 1 ≤ X) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (weight : Targets.ArithmeticWeight) (lower upper : ℕ) (hup : (upper : ℝ) ≤ X) :
    ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) * f n‖ ≤ 2 * X * (1 + Real.log (2 * X)) := by
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _n ∈ Icc lower upper, (1 + Real.log (2 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul]
        have hn' : (n : ℝ) ≤ 2 * X := by
          have : (n : ℝ) ≤ upper := by exact_mod_cast (mem_Icc.1 hn).2
          linarith
        have hw := cterm_weight_norm_le hX weight n hn'
        calc ‖(weight.value n : ℂ)‖ * ‖f n‖ ≤ (1 + Real.log (2 * X)) * 1 :=
              mul_le_mul hw (hf n) (norm_nonneg _) (by linarith)
          _ = _ := mul_one _
    _ = (Icc lower upper).card * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * (1 + Real.log (2 * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [Nat.card_Icc]
        have : ((upper + 1 - lower : ℕ) : ℝ) ≤ upper + 1 := by
          have : upper + 1 - lower ≤ upper + 1 := Nat.sub_le _ _
          exact_mod_cast this
        linarith

variable [Fact (IsIntegral ℤ β)]

/-- The minor-arc gap of the leading coefficient of a mode (Liouville bound of
`c:row-independence`). -/
theorem cterm_mode_gap {cL : ℝ} (hcL : 0 < cL)
    (hliou : ∀ κ : Fin (dimP β - 1) → ℤ, κ ≠ 0 →
      cL ≤ distZ (∑ i, (κ i : ℝ) * β ^ ((i : ℕ) + 1)) * ‖κ‖ ^ (dimP β - 1))
    {s : ℕ} (T L : ℕ) (hT : 0 < T) (hL : 1 ≤ L) (k : Fin s × Fin (dimP β - 1) → ℤ) (l0 : Fin s)
    (hrow : ∃ p, k (l0, p) ≠ 0) (hkL : ∀ i, |k i| ≤ L) (a : ℕ) (num : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    cL / ((L : ℝ) ^ (dimP β - 1) * T) / (q : ℝ) ^ dimP β ≤
      |((∑ p : Fin (dimP β - 1), (k (l0, p) : ℝ) * β ^ ((p : ℕ) + 1)) / T +
        (if (l0 : ℕ) = 0 then (a : ℝ) / T else 0)) - (num : ℝ) / (q : ℝ)| := by
  obtain ⟨p0, hp0⟩ := hrow
  have hd : 1 ≤ dimP β - 1 := by have := p0.2; omega
  set κ : Fin (dimP β - 1) → ℤ := fun p => (q : ℤ) * k (l0, p) with hκ
  have hκ0 : κ ≠ 0 := by
    intro h
    have := congrFun h p0
    simp only [hκ, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · omega
    · exact hp0 h1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hnorm : ‖κ‖ ≤ (q : ℝ) * L := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    rw [Int.norm_eq_abs, hκ]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
    have : ((|k (l0, p)| : ℤ) : ℝ) ≤ L := by exact_mod_cast hkL (l0, p)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hnpos : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  have hl := hliou κ hκ0
  set S : ℝ := ∑ p : Fin (dimP β - 1), (k (l0, p) : ℝ) * β ^ ((p : ℕ) + 1) with hS
  have hy : (∑ i, (κ i : ℝ) * β ^ ((i : ℕ) + 1)) = q * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hκ]; push_cast; ring
  rw [hy] at hl
  set a' : ℤ := if (l0 : ℕ) = 0 then (a : ℤ) else 0 with ha'
  have ha'R : (if (l0 : ℕ) = 0 then (a : ℝ) / T else 0) = (a' : ℝ) / T := by
    rw [ha']; split_ifs <;> simp
  rw [ha'R]
  have hdist : distZ ((q : ℝ) * S) ≤ |(q : ℝ) * S - ((num * T - q * a' : ℤ) : ℝ)| := round_le _ _
  have heq : (S / T + (a' : ℝ) / T) - (num : ℝ) / (q : ℝ) =
      ((q : ℝ) * S - ((num * T - q * a' : ℤ) : ℝ)) / ((q : ℝ) * T) := by
    push_cast
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * T)]
  -- `cL ≤ distZ · ‖κ‖^{d−1} ≤ distZ · (qL)^{d−1}`
  have hpow : ‖κ‖ ^ (dimP β - 1) ≤ ((q : ℝ) * L) ^ (dimP β - 1) :=
    pow_le_pow_left₀ hnpos.le hnorm _
  have hdz0 : 0 ≤ distZ ((q : ℝ) * S) := abs_nonneg _
  have h1 : cL ≤ |(q : ℝ) * S - ((num * T - q * a' : ℤ) : ℝ)| * ((q : ℝ) * L) ^ (dimP β - 1) :=
    hl.trans (mul_le_mul hdist hpow (by positivity) (abs_nonneg _))
  have hqd : (q : ℝ) ^ dimP β = (q : ℝ) ^ (dimP β - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  rw [div_div, le_div_iff₀ (by positivity), hqd]
  rw [mul_pow] at h1
  have : cL / ((L : ℝ) ^ (dimP β - 1) * T * ((q : ℝ) ^ (dimP β - 1) * q)) * ((q : ℝ) * T) =
      cL / ((q : ℝ) ^ (dimP β - 1) * (L : ℝ) ^ (dimP β - 1)) := by
    field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

theorem cterm_final_arith {y0 u x1 L1 P P1 K Z : ℝ} (hy : y0 + 1 ≤ 2 * x1)
    (hu : u ≤ 2 * K * x1 * P) (hL1 : 1 ≤ L1) (hP1 : L1 ≤ P1) (hLP : L1 * P = P1)
    (hx1 : 0 ≤ x1) (hZ : 0 ≤ Z) :
    (y0 + 1) * L1 + 2 * L1 * u ≤ (2 + 4 * K + 2 * Z) * x1 * P1 := by
  have h1 : (y0 + 1) * L1 ≤ 2 * x1 * P1 := by
    calc (y0 + 1) * L1 ≤ 2 * x1 * L1 := mul_le_mul_of_nonneg_right hy (by linarith)
      _ ≤ 2 * x1 * P1 := mul_le_mul_of_nonneg_left hP1 (by linarith)
  have h2 : 2 * L1 * u ≤ 4 * K * x1 * P1 := by
    calc 2 * L1 * u ≤ 2 * L1 * (2 * K * x1 * P) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = 4 * K * x1 * (L1 * P) := by ring
      _ = _ := by rw [hLP]
  have h3 : 0 ≤ 2 * Z * x1 * P1 := by
    have : 0 ≤ P1 := by linarith
    positivity
  nlinarith

/-- Paper: c:table-modes (proof). One nonconstant mode `k` of the common torus, twisted by
an additive character `a/T`, has a power saving on every initial interval. -/
theorem cterm_mode_sum (s : ℕ) :
    ∃ (Km c0 : ℝ) (A : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ ∀ (X : ℝ) (T L : ℕ), 2 ≤ X → 0 < T →
      1 ≤ L → (T : ℝ) * (L : ℝ) ^ (dimP β - 1) ≤ X ^ (1 / 8 : ℝ) →
      ∀ k : Fin s × Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ L) →
      ∀ (a : ℕ) (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
            e (∑ i, (k i : ℝ) * cTermParam β s T n i + (a : ℝ) / T * n)‖ ≤
          Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
  obtain ⟨K, c, A, hK, hc, hDy⟩ := cterm_dyadic_minor_unif s
  obtain ⟨cL, hcL, hliou⟩ := calg_liouville (β := β)
  set d := dimP β with hd
  set ρ0 : ℝ := 1 / (8 * ((d : ℝ) + 1)) with hρ0
  have hρ0pos : 0 < ρ0 := by rw [hρ0]; positivity
  have hρ0d : ρ0 * ((d : ℝ) + 1) = 1 / 8 := by rw [hρ0]; field_simp
  have hρ0le : ρ0 ≤ 1 / 8 := by
    rw [hρ0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    linarith
  set c0 : ℝ := min (c * ρ0) (1 / 8) with hc0
  have hc0pos : 0 < c0 := lt_min (mul_pos hc hρ0pos) (by norm_num)
  have hc0le : c0 ≤ 1 / 8 := min_le_right _ _
  set X1 : ℝ := max (max 9 ((2 : ℝ) ^ (8 * (d + 1)))) ((2 / cL) ^ 4) with hX1
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨2 + 4 * K + 2 * X1 ^ c0, c0, A + 1, by positivity, hc0pos, hc0le, ?_⟩
  intro X T L hX hT hL hTL k hk hkL a weight lower upper hup
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  have hXc : X = X ^ (1 - c0) * X ^ c0 := by
    rw [← Real.rpow_add hX0]; simp
  have hXc0 : 0 ≤ X ^ (1 - c0) := Real.rpow_nonneg hX0.le _
  have hpowA : 1 + Real.log (2 * X) ≤ (1 + Real.log (2 * X)) ^ (A + 1) := by
    calc 1 + Real.log (2 * X) = (1 + Real.log (2 * X)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  by_cases hsmall : X < X1
  · -- trivial range
    have htriv := cterm_trivial_Icc (by linarith) (fun n => e (∑ i, (k i : ℝ) *
      cTermParam β s T n i + (a : ℝ) / T * n)) (fun n => (norm_e _).le) weight lower upper hup
    refine htriv.trans ?_
    have h1 : X ^ c0 ≤ X1 ^ c0 := Real.rpow_le_rpow hX0.le hsmall.le hc0pos.le
    have h2 : 2 * X ≤ 2 * X1 ^ c0 * X ^ (1 - c0) := by
      have := mul_le_mul_of_nonneg_left h1 hXc0
      calc 2 * X = 2 * (X ^ (1 - c0) * X ^ c0) := by rw [← hXc]
        _ ≤ 2 * (X ^ (1 - c0) * X1 ^ c0) := by linarith
        _ = _ := by ring
    have hK4 : 0 ≤ (2 + 4 * K) * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ (A + 1) := by
      have : 0 ≤ (1 + Real.log (2 * X)) ^ (A + 1) := by positivity
      have : 0 ≤ 2 + 4 * K := by linarith
      positivity
    calc 2 * X * (1 + Real.log (2 * X)) ≤ 2 * X1 ^ c0 * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ (A + 1) :=
          mul_le_mul h2 hpowA (by linarith) (by positivity)
      _ ≤ _ := by nlinarith
  push Not at hsmall
  have hX9 : 9 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hsmall)
  have hX2 : (2 : ℝ) ^ (8 * (d + 1)) ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hsmall)
  have hXcL : (2 / cL) ^ 4 ≤ X := (le_max_right _ _).trans hsmall
  -- the parameters
  set Y0 : ℝ := X ^ (1 / 2 : ℝ) with hY0
  set R : ℝ := X ^ ρ0 with hR
  set γ : ℝ := cL / ((L : ℝ) ^ (d - 1) * T) with hγ
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hY03 : 3 ≤ Y0 := by
    have : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hY0, ← this]
    exact Real.rpow_le_rpow (by norm_num) hX9 (by norm_num)
  have hY0X : Y0 ≤ X := by
    rw [hY0]
    calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X
  have hR2 : 2 ≤ R := by
    have : ((2 : ℝ) ^ (8 * (d + 1))) ^ ρ0 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : ((8 * (d + 1) : ℕ) : ℝ) * ρ0 = 1 := by push_cast; rw [hρ0]; field_simp
      rw [this, Real.rpow_one]
    rw [hR, ← this]
    exact Real.rpow_le_rpow (by positivity) hX2 hρ0pos.le
  have hRY0 : R ≤ Y0 := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hRd : R ^ (d + 1) = X ^ (1 / 8 : ℝ) := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    push_cast; rw [hρ0d]
  have hRγ : R ^ (d + 1) < γ * Y0 := by
    rw [hRd]
    have h18 : 0 < X ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have h14 : 2 / cL ≤ X ^ (1 / 4 : ℝ) := by
      have : ((2 / cL) ^ 4) ^ (1 / 4 : ℝ) = 2 / cL := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← this]
      exact Real.rpow_le_rpow (by positivity) hXcL (by norm_num)
    have hsplit : Y0 = X ^ (1 / 4 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
      rw [hY0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
    have hTL' : (L : ℝ) ^ (d - 1) * T ≤ X ^ (1 / 8 : ℝ) := by linarith [hTL]
    have hden : 0 < (L : ℝ) ^ (d - 1) * T := by positivity
    rw [hγ, hsplit, div_mul_eq_mul_div, lt_div_iff₀ hden]
    have h2 : 2 ≤ cL * X ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hcL] at h14; linarith
    calc X ^ (1 / 8 : ℝ) * ((L : ℝ) ^ (d - 1) * T) ≤ X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hTL' h18.le
      _ < cL * X ^ (1 / 4 : ℝ) * (X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) := by
          have : 0 < X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by positivity
          nlinarith
      _ = _ := by ring
  -- the leading row
  classical
  set Lset := (univ : Finset (Fin s)).filter (fun l => ∃ p, k (l, p) ≠ 0) with hLset
  have hne : Lset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hk
    funext i
    by_contra hi
    have : i.1 ∈ Lset := mem_filter.2 ⟨mem_univ _, i.2, hi⟩
    rw [h] at this; simp at this
  set l0 := Lset.max' hne with hl0
  have hl0mem : l0 ∈ Lset := Lset.max'_mem hne
  have hrow : ∃ p, k (l0, p) ≠ 0 := (mem_filter.1 hl0mem).2
  have hkz : ∀ i : Fin s × Fin (d - 1), l0 < i.1 → k i = 0 := by
    intro i hi
    by_contra h
    have : i.1 ∈ Lset := mem_filter.2 ⟨mem_univ _, i.2, h⟩
    exact absurd (Lset.le_max' _ this) (not_le.2 hi)
  have hsum : ∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
      e (∑ i, (k i : ℝ) * cTermParam β s T n i + (a : ℝ) / T * n) =
      ∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
        e ((ctermModePoly β s (d - 1) T k a).eval (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← cterm_modePoly_eval]
    rfl
  rw [hsum]
  have hgap : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
      γ / (q : ℝ) ^ d ≤ |(ctermModePoly β s (d - 1) T k a).coeff ((l0 : ℕ) + 1) -
        (num : ℝ) / (q : ℝ)| := by
    intro num q hq _
    rw [cterm_modePoly_coeff]
    exact cterm_mode_gap hcL hliou T L hT hL k l0 hrow hkL a num q hq
  have hb := hDy ((l0 : ℕ) + 1) (by omega) (by have := l0.2; omega) X Y0 R γ d hY03 hY0X hR2 hRY0
    hγpos hRγ _ (cterm_modePoly_natDegree s (d - 1) T k a l0 hkz) hgap weight lower upper hup
  refine hb.trans ?_
  -- final arithmetic
  have hY0b : Y0 + 1 ≤ 2 * X ^ (1 - c0) := by
    have h1 : Y0 ≤ X ^ (1 - c0) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 1 ≤ X ^ (1 - c0) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have hRc : R ^ (-c) ≤ X ^ (-c0) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
      have : c0 ≤ c * ρ0 := min_le_left _ _
      nlinarith)
  have hY0c : Y0 ^ (-1 / 4 : ℝ) ≤ X ^ (-c0) := by
    rw [hY0, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXX : X * X ^ (-c0) = X ^ (1 - c0) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hmain : K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) ≤
      2 * K * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
    have hA0 : 0 ≤ (1 + Real.log (2 * X)) ^ A := by positivity
    calc K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) ≤
        K * X * (1 + Real.log (2 * X)) ^ A * (X ^ (-c0) + X ^ (-c0)) := by gcongr
      _ = 2 * K * (X * X ^ (-c0)) * (1 + Real.log (2 * X)) ^ A := by ring
      _ = _ := by rw [hXX]
  have hpowS : (1 + Real.log (2 * X)) * (1 + Real.log (2 * X)) ^ A =
      (1 + Real.log (2 * X)) ^ (A + 1) := by rw [pow_succ]; ring
  have hfin := cterm_final_arith hY0b hmain hL1 hpowA hpowS hXc0
    (Real.rpow_nonneg hX1pos.le c0)
  exact hfin

end GelfondSarnak.PisotNumeration
