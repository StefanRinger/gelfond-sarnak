import GelfondSarnak.PisotNumeration.CFPrTEquid

/-!
# The class law under translations and on the common torus

Paper, Lemma `c:ray-tori`, eqs. `c:common-torus`, `c:class-torus-law`: the class law
`ν_{r,M'} = law(x_r + Ut)` depends only on `r mod M'` (a shift of `r` by `M'` translates `t` by
`α` and `x` by the integral vector `a`), and the Haar average over the common torus
`(𝕋^{d−1})^s` of a function of the common-torus point `x_{j,u}(t)` is the class law of
`P(u + j) + b_j` (`cfprt_haar_affine` and the translation invariance of the Haar measure).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset MeasureTheory

/-- Translation invariance of the cube average of a `ℤ^ι`-periodic function. -/
theorem cfprt_haar_translate {ι : Type} [Fintype ι] (h : (ι → ℝ) → ℂ)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), h (t + fun i => (z i : ℝ)) = h t)
    (hmeas : AEStronglyMeasurable h (volume.restrict (cTermCube ι))) (c : ι → ℝ) :
    ∫ t in cTermCube ι, h (t + c) = ∫ t in cTermCube ι, h t := by
  set H : UnitAddTorus ι → ℂ := fun y => h (cfprtSec y) with hH
  have hHm : AEStronglyMeasurable H volume := hmeas.comp_measurePreserving cfprt_sec_mp
  have hG : AEStronglyMeasurable (fun y => H (ctermProj c + y)) volume :=
    hHm.comp_measurePreserving (measurePreserving_add_left volume (ctermProj c))
  rw [cfprt_cube_eq_torus h hper hmeas]
  have e1 : ∫ t in cTermCube ι, h (t + c) = ∫ t in cTermCube ι, H (ctermProj c + ctermProj t) := by
    refine setIntegral_congr_fun cfprt_measurableSet_cube fun t _ => ?_
    simp only [hH]
    have : ctermProj c + ctermProj t = ctermProj (t + c) := by
      funext i
      simp only [ctermProj, Pi.add_apply]
      rw [← AddCircle.coe_add, add_comm]
    rw [this, cfprt_descend_eq h hper]
  rw [e1, cfprt_integral_cube _ hG, integral_add_left_eq_self]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The class law is invariant under a translation of the base point in the image of `U`. -/
theorem cfprt_law_translate (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hpw : CFPrTAffPW g) (x : Fin (dimP β) → ℝ) (c : Fin (dimP β - 1) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    cfprtLaw U g (fun k => x k + (z k : ℝ) + ∑ p, (U k p : ℝ) * c p) = cfprtLaw U g x := by
  unfold cfprtLaw
  rw [← cfprt_haar_translate _ (cfprt_pull_periodic hper x U) (cfprt_aesm hg1 hpw x _) c]
  refine setIntegral_congr_fun cfprt_measurableSet_cube fun t _ => ?_
  have : ctermXa (β := β) (fun k => x k + (z k : ℝ) + ∑ p, (U k p : ℝ) * c p)
      (fun k p => (U k p : ℝ)) t =
      ctermXa (β := β) x (fun k p => (U k p : ℝ)) (t + c) + fun k => (z k : ℝ) := by
    funext k
    simp only [ctermXa, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [this, hper]

/-- Paper, eq. `c:class-torus-law`: the class law of `m x₁` depends only on `m mod M'`, for
`x₁ = (a + Uα)/M'`. -/
theorem cfprt_law_congr (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (a : Fin (dimP β) → ℤ)
    {M' : ℕ} (hM' : 0 < M') {x₁ : Fin (dimP β) → ℝ}
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hpw : CFPrTAffPW g) {m₁ m₂ : ℤ} (hm : (M' : ℤ) ∣ m₂ - m₁) :
    cfprtLaw U g (fun k => (m₂ : ℝ) * x₁ k) = cfprtLaw U g (fun k => (m₁ : ℝ) * x₁ k) := by
  obtain ⟨e, he⟩ := hm
  have hM'0 : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'.ne'
  have hm2 : (m₂ : ℝ) = m₁ + M' * e := by
    have : ((m₂ - m₁ : ℤ) : ℝ) = ((M' * e : ℤ) : ℝ) := by rw [he]
    push_cast at this; linarith
  have : (fun k => (m₂ : ℝ) * x₁ k) = fun k => (m₁ : ℝ) * x₁ k + ((e * a k : ℤ) : ℝ) +
      ∑ p, (U k p : ℝ) * ((e : ℝ) * β ^ ((p : ℕ) + 1)) := by
    funext k
    rw [hm2, hrep k]
    push_cast
    have : ∑ p, (U k p : ℝ) * ((e : ℝ) * β ^ ((p : ℕ) + 1)) =
        (e : ℝ) * ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]
    field_simp
    ring
  rw [this, cfprt_law_translate U hg1 hper hpw]

/-- Paper: c:ray-tori (eqs. `c:common-torus`, `c:class-torus-law`): the Haar average over the
common torus of a function of the common-torus point `x_{j,u}(t)` is the class law of
`P(u + j) + b_j`, if the leading coefficient `a_{j,s}` does not vanish. -/
theorem cfprt_torus_haar (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (a : Fin (dimP β) → ℤ)
    {M' : ℕ} (hM' : 0 < M') {x₁ : Fin (dimP β) → ℝ}
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    {g : (Fin (dimP β) → ℝ) → ℂ} (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), g (y + fun k => (z k : ℝ)) = g y)
    (hpw : CFPrTAffPW g) {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0) (vu vj : ℤ) :
    cTermHaar (fun θ => g (cTermTorusPt a U M' vu vj A θ)) =
      cfprtLaw U g (fun k => (vu : ℝ) * x₁ k) := by
  have hM'0 : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'.ne'
  set x0 : Fin (dimP β) → ℝ := fun k => (a k : ℝ) * vu / M' +
    (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * vj / M' with hx0
  set h : (Fin (dimP β - 1) → ℝ) → ℂ := fun t => g (ctermXa (β := β) x0 (fun k p => (U k p : ℝ)) t)
    with hh
  have hG := cfprt_haar_affine (ι := Fin (dimP β - 1)) h (cfprt_pull_periodic hper x0 U)
    (cfprt_aesm hg1 hpw x0 _) A l₀ hA
  have e1 : cTermHaar (fun θ => g (cTermTorusPt a U M' vu vj A θ)) =
      ∫ θ in cTermCube (Fin s × Fin (dimP β - 1)), h (fun p => ∑ l, (A l : ℝ) * θ (l, p)) := by
    unfold cTermHaar
    congr 1
    funext θ
    simp only [hh]
    congr 1
    funext k
    simp only [cTermTorusPt, ctermXa, hx0]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, hG]
  -- the base point is `vu x₁` translated in the image of `U`
  have e2 : x0 = fun k => (vu : ℝ) * x₁ k +
      ∑ p, (U k p : ℝ) * (β ^ ((p : ℕ) + 1) * ((vj : ℝ) - vu) / M') := by
    funext k
    rw [hx0, hrep k]
    have : ∑ p, (U k p : ℝ) * (β ^ ((p : ℕ) + 1) * ((vj : ℝ) - vu) / M') =
        (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((vj : ℝ) - vu) / M' := by
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]
    field_simp
    ring
  have := cfprt_law_translate U hg1 hper hpw (fun k => (vu : ℝ) * x₁ k)
    (fun p => β ^ ((p : ℕ) + 1) * ((vj : ℝ) - vu) / M') (fun _ => 0)
  simp only [Int.cast_zero, add_zero] at this
  rw [← e2] at this
  exact this

end GelfondSarnak.PisotNumeration

/-!
# The all-class failure mass (clause 3 of `CFPrmTerminalHyp`)

Paper, Theorem `c:finite-state-primes`, proof of `c:averaged-calibration`: "the average over
`u mod T` of `δ(P(u) + b)` is the finite-table law of the failure indicator along `P(n) + b`,
hence `O(H^{−c₀})` by Lemma `c:marker-failure`". Precisely: on the class `n ≡ u (mod s!M')`
the failure indicator of `P(n) + b` is a function of the common-torus parameter
(`c:common-torus`), the fixed-`H` part of Lemma `c:table-modes` (unit weight, `H → ∞`)
replaces it by its Haar average, which is the class law of `P(u) + b` (`cfprt_torus_haar`), and
the count of the failures is `O(XH^{−c₀})`.

* `cfprt_count_mod_ge`: `#{n ≤ J : n ≡ u (T)} ≥ J/T − 2`;
* `cfprt_cl3_core`: `(1/T')∑_{u<T'} ν_{P(u)+b}(F) ≤ C₀` if `∑_{n≤X} F(x_{P(n)+b}) ≤ C₀X`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset MeasureTheory

theorem cfprt_count_mod_ge {T : ℕ} (hT : 0 < T) {u : ℕ} (hu : u < T) (J : ℕ) :
    (J : ℝ) / T - 2 ≤ (((Icc 1 J).filter (fun n => n % T = u)).card : ℝ) := by
  have h1 := (cfprm_count_bounds (M := T) hT (u : ZMod T) (J + 1)).1
  unfold progressionCount at h1
  have hsub : (range (J + 1)).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) ⊆
      insert 0 ((Icc 1 J).filter (fun n => n % T = u)) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_insert, mem_filter, mem_Icc]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr ⟨⟨hpos, by omega⟩, ?_⟩
      have := (ZMod.natCast_eq_natCast_iff' n u T).1 hn.2
      rwa [Nat.mod_eq_of_lt hu] at this
  have hc := (card_le_card hsub).trans (card_insert_le _ _)
  have hc' : ((((range (J + 1)).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T))).card : ℕ) :
      ℝ) ≤ (((Icc 1 J).filter (fun n => n % T = u)).card : ℝ) + 1 := by exact_mod_cast hc
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have : (J : ℝ) / T ≤ ((J + 1 : ℕ) : ℝ) / T := by
    rw [div_le_div_iff_of_pos_right hT0]; push_cast; linarith
  linarith

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The class law of a real function is real. -/
theorem cfprt_law_ofReal (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (F : (Fin (dimP β) → ℝ) → ℝ)
    (x : Fin (dimP β) → ℝ) :
    cfprtLaw U (fun y => (F y : ℂ)) x =
      ((∫ t in cTermCube (Fin (dimP β - 1)),
        F (ctermXa (β := β) x (fun k p => (U k p : ℝ)) t) : ℝ) : ℂ) := by
  unfold cfprtLaw
  exact integral_ofReal

theorem cfprt_law_re_nonneg (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    {F : (Fin (dimP β) → ℝ) → ℝ} (hF0 : ∀ y, 0 ≤ F y) (x : Fin (dimP β) → ℝ) :
    0 ≤ (cfprtLaw U (fun y => (F y : ℂ)) x).re := by
  rw [cfprt_law_ofReal, Complex.ofReal_re]
  exact setIntegral_nonneg cfprt_measurableSet_cube fun _ _ => hF0 _

/-- Paper: c:finite-state-primes (proof of `c:averaged-calibration`): the class laws of a
failure function `F` of the torus point, averaged over the classes `u mod s!M'` along
`P(u) + b`, are bounded by the density `C₀` of `F` along `P(n) + b`. From the common torus
(`c:common-torus`), the fixed-`H` part of Lemma `c:table-modes` with unit weight and
`cfprt_torus_haar`. -/
theorem cfprt_cl3_core (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    {F : (Fin (dimP β) → ℝ) → ℝ} (hF0 : ∀ y, 0 ≤ F y) (hF1 : ∀ y, F y ≤ 1)
    (hper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), F (y + fun k => (z k : ℝ)) = F y)
    (hpw : CFPrTAffPW (fun y => (F y : ℂ))) (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (P : Polynomial ℚ) {s : ℕ} (hs : 1 ≤ s) (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0)
    (b : ℤ)
    (hct : ∀ u n : ℕ, n ≡ u [MOD s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β s (s.factorial * M') n) k + z k)
    {C₀ : ℝ} (hcnt : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∑ n ∈ Icc 1 ⌊X⌋₊, F (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) ≤ C₀ * X) :
    ((s.factorial * M' : ℕ) : ℝ)⁻¹ * ∑ u ∈ range (s.factorial * M'),
      (cfprtLaw U (fun y => (F y : ℂ)) (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)).re ≤ C₀ := by
  classical
  set T := s.factorial * M' with hTdef
  have hT : 0 < T := Nat.mul_pos (Nat.factorial_pos s) hM'
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set g : (Fin (dimP β) → ℝ) → ℂ := fun y => (F y : ℂ) with hg
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 y)]; exact hF1 y
  have hgper : ∀ (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
      g (y + fun k => (z k : ℝ)) = g y := fun y z => by simp only [hg, hper]
  set ℓ : ℕ → ℝ := fun u =>
    (cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)).re with hℓ
  have hℓ0 : ∀ u, 0 ≤ ℓ u := fun u => cfprt_law_re_nonneg U hF0 _
  have hℓ1 : ∀ u, ℓ u ≤ 1 := fun u =>
    (Complex.re_le_norm _).trans (cfprt_law_norm_le U hg1 _)
  set f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun u θ =>
    g (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ) with hf
  have hf1 : ∀ u θ, ‖f u θ‖ ≤ 1 := fun _ _ => hg1 _
  have hHaar : ∀ u, cTermHaar (f u) = cfprtLaw U g (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k) :=
    fun u => cfprt_torus_haar U a hM' hrep hg1 hgper hpw A l₀ hA _ _
  -- the complexity of the pullbacks
  have hpwu : ∀ u : ℕ, ∃ N : ℕ, ∀ N' : ℝ, (N : ℝ) ≤ N' → CTermPiecewise (f u) N' := by
    intro u
    exact cfprt_piecewise hpw (ι := Fin s × Fin (dimP β - 1))
      (fun k => (a k : ℝ) * ((intEval P u + b : ℤ) : ℝ) / M' +
        (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * ((intEval P 0 + b : ℤ) : ℝ) / M')
      (fun k lp => (U k lp.2 : ℝ) * (A lp.1 : ℝ))
  choose Nu hNu using hpwu
  set Nmax : ℕ := ∑ u ∈ range T, Nu u with hNmax
  have hNle : ∀ u < T, Nu u ≤ Nmax := fun u hu =>
    Finset.single_le_sum (f := Nu) (fun _ _ => Nat.zero_le _) (mem_range.2 hu)
  obtain ⟨-, -, -, Kt, -, -, -, -, hfix⟩ := cTermTableModes_holds β hP hβZ s hs 1 le_rfl
  obtain ⟨X₁, hX₁⟩ := hcnt
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set H : ℝ := max ((Nmax : ℝ) + 2) (max ((T : ℝ) + 2) (3 * |Kt| / ε + 2)) with hH
  have hH2 : 2 ≤ H := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) Nmax]) (le_max_left _ _)
  have hH0 : 0 < H := by linarith
  have hTH : (T : ℝ) ≤ H ^ 1 := by
    rw [pow_one]; exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hHK : Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ ε / 3 := by
    have h1 : H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ H⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : |Kt| * H⁻¹ ≤ ε / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hH0]
      have : 3 * |Kt| / ε + 2 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
      rw [div_add' _ _ _ hε.ne', div_le_iff₀ hε] at this
      nlinarith [abs_nonneg Kt]
    calc Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) ≤ |Kt| * H ^ (-(6 * (1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Kt| * H⁻¹ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ ε / 3 := h2
  have hpwT : ∀ u < T, CTermPiecewise (f u) (H ^ 1) := by
    intro u hu
    apply hNu u
    have h1 : (Nu u : ℝ) ≤ Nmax := by exact_mod_cast hNle u hu
    have h2 : (Nmax : ℝ) + 2 ≤ H := le_max_left _ _
    rw [pow_one]; linarith
  obtain ⟨X₀, hX₀⟩ := hfix H hH2 T hT hTH (ε / 3) (by positivity)
  set X : ℝ := max (max X₀ X₁) (max 1 (3 * (1 + 2 * T) / ε + 1)) with hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hX0 : 0 < X := by linarith
  set J := ⌊X⌋₊ with hJ
  have hJX : (J : ℝ) ≤ X := Nat.floor_le hX0.le
  have hJX' : X - 1 ≤ (J : ℝ) := (Nat.sub_one_lt_floor X).le
  have hb := hX₀ X ((le_max_left _ _).trans (le_max_left _ _)) f hf1 hpwT .unit 1 J le_rfl hJX
  have hu1 : ∀ n ∈ Icc 1 J, ((Targets.ArithmeticWeight.unit.value n : ℝ) : ℂ) = 1 := by
    intro n hn
    have : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
    simp [Targets.ArithmeticWeight.value, this]
  set D : ℕ → ℂ := fun u => ∑ n ∈ (Icc 1 J).filter (fun n => n % T = u), f u (cTermParam β s T n) -
    cTermHaar (f u) * (((Icc 1 J).filter (fun n => n % T = u)).card : ℂ) with hD
  have hbD : ∑ u ∈ range T, ‖D u‖ ≤ (Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) + ε / 3) * X := by
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hD]
    congr 2
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [hu1 n (mem_filter.1 hn).1, one_mul]
    · rw [Finset.sum_congr rfl fun n hn => hu1 n (mem_filter.1 hn).1, sum_const, nsmul_eq_mul,
        mul_one]
  -- the failure sum along the classes
  have hfib : ∑ u ∈ range T, ∑ n ∈ (Icc 1 J).filter (fun n => n % T = u),
      f u (cTermParam β s T n) = ∑ n ∈ Icc 1 J, g (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Icc 1 J) (t := range T) (g := fun n => n % T)
      (fun n _ => mem_range.2 (Nat.mod_lt _ hT))]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n hn => ?_
    have hnu : n % T = u := (mem_filter.1 hn).2
    obtain ⟨z, hz⟩ := hct u n (by rw [← hnu]; exact (Nat.mod_modEq n T).symm)
    have : (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A (cTermParam β s T n) +
          fun k => (z k : ℝ) := funext fun k => hz k
    rw [this, hgper]
  have hsumg : ∑ n ∈ Icc 1 J, g (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) =
      ((∑ n ∈ Icc 1 J, F (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) : ℝ) : ℂ) := by
    simp only [hg]; push_cast; rfl
  have hcnt' := hX₁ X ((le_max_right _ _).trans (le_max_left _ _))
  -- the real parts
  have hkey : ∑ u ∈ range T, ℓ u * (((Icc 1 J).filter (fun n => n % T = u)).card : ℝ) ≤
      C₀ * X + (2 * ε / 3) * X := by
    have e1 : ∑ u ∈ range T, cTermHaar (f u) * (((Icc 1 J).filter (fun n => n % T = u)).card : ℂ) =
        ∑ n ∈ Icc 1 J, g (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) - ∑ u ∈ range T, D u := by
      rw [← hfib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hD]; ring
    have e2 : ∑ u ∈ range T, ℓ u * (((Icc 1 J).filter (fun n => n % T = u)).card : ℝ) =
        (∑ u ∈ range T, cTermHaar (f u) *
          (((Icc 1 J).filter (fun n => n % T = u)).card : ℂ)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hHaar u, ← Complex.ofReal_natCast, Complex.re_mul_ofReal]
    rw [e2, e1, Complex.sub_re, hsumg, Complex.ofReal_re]
    have h3 : -(∑ u ∈ range T, D u).re ≤ ∑ u ∈ range T, ‖D u‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _))
    have h4 : (Kt * H ^ (-(6 * (1 : ℕ) : ℝ)) + ε / 3) * X ≤ (2 * ε / 3) * X :=
      mul_le_mul_of_nonneg_right (by linarith) hX0.le
    linarith
  have hlow : ∑ u ∈ range T, ℓ u * ((J : ℝ) / T - 2) ≤
      ∑ u ∈ range T, ℓ u * (((Icc 1 J).filter (fun n => n % T = u)).card : ℝ) :=
    Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (cfprt_count_mod_ge hT (mem_range.1 hu) J) (hℓ0 u)
  set Sℓ := ∑ u ∈ range T, ℓ u with hSℓ
  have hS0 : 0 ≤ Sℓ := Finset.sum_nonneg fun u _ => hℓ0 u
  have hST : Sℓ ≤ T := by
    calc Sℓ ≤ ∑ _u ∈ range T, (1 : ℝ) := Finset.sum_le_sum fun u _ => hℓ1 u
      _ = T := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul] at hlow
  -- `Sℓ X / T ≤ C₀X + (2ε/3)X + 1 + 2T`
  have h5 : Sℓ * ((X - 1) / T - 2) ≤ Sℓ * ((J : ℝ) / T - 2) :=
    mul_le_mul_of_nonneg_left (by
      have : (X - 1) / T ≤ (J : ℝ) / T := div_le_div_of_nonneg_right hJX' hT0.le
      linarith) hS0
  have h6 : Sℓ / T * X ≤ C₀ * X + (2 * ε / 3) * X + (1 + 2 * T) := by
    have e : Sℓ * ((X - 1) / T - 2) = Sℓ / T * X - Sℓ / T - 2 * Sℓ := by field_simp
    have h7 : Sℓ / T ≤ 1 := by rw [div_le_one hT0]; exact hST
    nlinarith
  have hXε : (1 + 2 * T) / X < ε / 3 := by
    have hXb : 3 * (1 + 2 * T) / ε + 1 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_lt_iff₀ hX0]
    rw [div_add' _ _ _ hε.ne', div_le_iff₀ hε] at hXb
    nlinarith
  have h8 : Sℓ / T ≤ C₀ + 2 * ε / 3 + (1 + 2 * T) / X := by
    rw [← sub_nonneg]
    have : (C₀ + 2 * ε / 3 + (1 + 2 * T) / X - Sℓ / T) * X ≥ 0 := by
      rw [sub_mul, add_mul, add_mul, div_mul_cancel₀ _ hX0.ne']; linarith
    exact nonneg_of_mul_nonneg_left this hX0
  rw [inv_mul_eq_div]
  push_cast
  linarith

end GelfondSarnak.PisotNumeration
