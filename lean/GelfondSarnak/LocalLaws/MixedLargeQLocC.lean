import GelfondSarnak.LocalLaws.MixedLargeQLocA
import GelfondSarnak.LocalLaws.MixedLargeQLocB

/-!
# Mixed character bounds, case Q: the lower windows after the upper elimination

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, "Affine relations and inactive
lower windows", case Q, and Section `cllt:jointtree`, row "Enlarged arguments" of Table
`cllt:upper-parameter-table`: "By the prior smoothing, replacing a lower Zeckendorf factor by its
value at `t = 0` costs `O(N^{-A_*})` uniformly even for adaptive `z`. This gives a factor of
modulus at most one constant in `t`." and "The congruence makes inactive lower factors constant in
`t` in case Q; (`cllt:jointlow`) removes them inside the absolute mean at cost `O(N^{-A_*})`."

At one point of the history of `c:upper-tree` (cube vertices `z_σ ≡ x (mod R_0)`,
`|z_σ| ≤ 2N²`), the absolute lower mean of `c:upper-tree` with the lower factors of case Q
(`mixedQLower`: smoothed Zeckendorf function times the ordinary lower windows `u = 1, …, H_1`)
is at most the lower quantity of the integer-base lower selection (`mixedQLowQuantity`) of the
datum `mixedQLowOf` (retained windows at `(g, h_*)`, one per vertex; discarded windows at all
other `(i, u)`, one per vertex), plus `2^A n_g · 2N^{-A_*}` (`mixedQ_lowerMean_le`).

The `t`-range `[1, T]` of `c:upper-tree` becomes `[0, T)` by moving `Ω_i(x)` into the base
points.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-! ## 1. Elementary lemmas -/

/-- Telescoping for factors of modulus at most one: `‖∏ a − ∏ b‖ ≤ ∑ ‖a − b‖`. -/
theorem mixedQ_norm_prod_sub_prod_le {α : Type} [DecidableEq α] (s : Finset α) (a b : α → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hprodb : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hb'
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    have h1 : ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
      rw [norm_mul]
      calc ‖a j‖ * ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ :=
            mul_le_mul haj (ih ha' hb') (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 : ‖(a j - b j) * ∏ i ∈ s, b i‖ ≤ ‖a j - b j‖ := by
      rw [norm_mul]
      calc ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ ≤ ‖a j - b j‖ * 1 :=
            mul_le_mul_of_nonneg_left hprodb (norm_nonneg _)
        _ = _ := mul_one _
    calc _ ≤ ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)‖ + ‖(a j - b j) * ∏ i ∈ s, b i‖ :=
          norm_add_le _ _
      _ ≤ ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ := add_le_add h1 h2
      _ = _ := add_comm _ _

/-- The mean over `[1, T]` is the mean over `[0, T)` of the shifted function. -/
theorem mixedQ_cupMean_eq (T : ℕ) (f : ℤ → ℂ) :
    cupMean T f = intervalMean 0 T (fun t => f (t + 1)) := by
  unfold cupMean intervalMean intervalSum
  congr 1
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    congr 1
    simp only [zero_add]
    push_cast
    rfl

/-- A periodic function with Lipschitz constant `K` moves by at most `K ‖x − x'‖`. -/
theorem mixedQ_periodic_lipschitz {g : ℝ → ℂ} (hper : ∀ x, g (x + 1) = g x) {K : ℝ}
    (hlip : ∀ x x', ‖g x - g x'‖ ≤ K * |x - x'|) (x x' : ℝ) :
    ‖g x - g x'‖ ≤ K * distZ (x - x') := by
  have hint : ∀ (n : ℤ) (y : ℝ), g (y + n) = g y := by
    intro n y
    induction n using Int.induction_on generalizing y with
    | zero => simp
    | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    | pred n ih =>
      have := hper (y + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show y + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at this
      exact this.symm
  have e : g x = g (x - (round (x - x') : ℝ)) := by
    rw [← hint (round (x - x')) (x - (round (x - x') : ℝ)), sub_add_cancel]
  rw [e]
  have := hlip (x - (round (x - x') : ℝ)) x'
  refine this.trans (le_of_eq ?_)
  unfold distZ
  congr 2
  ring

/-- `cupConj` of a scalar digit window: the weight changes sign at odd vertices. -/
def mixedQSgn {A : ℕ} (σ : Fin A → Bool) : ℝ :=
  if Odd (Finset.univ.filter fun k => σ k = true).card then -1 else 1

theorem mixedQ_cupConj_digitWindow {A : ℕ} (σ : Fin A → Bool) (q Q : ℕ) (c x : ℝ) :
    cupConj σ (digitWindow q Q (fun d => c * (d : ℝ)) x) =
      digitWindow q Q (fun n => (n : ℝ) * (mixedQSgn σ * c)) x := by
  unfold cupConj mixedQSgn
  split_ifs with h
  · rw [← digitWindow_neg]
    congr 1
    funext d
    ring
  · congr 1
    funext d
    ring

theorem mixedQ_norm_cupConj {A : ℕ} (σ : Fin A → Bool) (z : ℂ) : ‖cupConj σ z‖ = ‖z‖ := by
  unfold cupConj
  split_ifs
  · exact Complex.norm_conj z
  · rfl

theorem mixedQ_cupConj_sub {A : ℕ} (σ : Fin A → Bool) (z w : ℂ) :
    cupConj σ z - cupConj σ w = cupConj σ (z - w) := by
  unfold cupConj
  split_ifs
  · exact (map_sub _ _ _).symm
  · rfl

theorem mixedQ_cupConj_mul {A : ℕ} (σ : Fin A → Bool) (z w : ℂ) :
    cupConj σ (z * w) = cupConj σ z * cupConj σ w := by
  unfold cupConj
  split_ifs
  · exact map_mul _ _ _
  · rfl

/-! ## 2. The lower datum at one point of the history -/

/-- The discarded lower pairs `(i, u)`, `1 ≤ u ≤ H_1`, `(i, u) ≠ (g, h_*)`. -/
def mixedQDisc (sh : MixedQShape) (ε N : ℝ) : Finset (Fin sh.ng × ℕ) :=
  (Finset.univ ×ˢ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N)).erase
    (sh.g₀, mixedQHstar sh.q sh.s ε N)

/-- The retained weights `F_{Q, ±w}` at the vertices (scalar weight `α`, group sign). -/
def mixedQRetW (sh : MixedQShape) (α : ℝ) {A : ℕ} (σ : Fin A → Bool) : ℕ → ℝ :=
  fun n => (n : ℝ) * (mixedQSgn σ * (ccharSign sh.g₀ * α))

/-- The discarded weights. -/
def mixedQDiscW (sh : MixedQShape) (ε N α : ℝ) {A : ℕ}
    (κ : (Fin A → Bool) × ↥(mixedQDisc sh ε N)) : ℕ → ℝ :=
  fun n => (n : ℝ) * (mixedQSgn κ.1 * (ccharSign (κ.2 : Fin sh.ng × ℕ).1 * α))

/-- The lower datum at one point of the history: cube vertices `z`, outer variable `x`. -/
def mixedQLowOf (sh : MixedQShape) (ε N : ℝ) (D : MixedQDatum sh) {A : ℕ}
    (z : (Fin A → Bool) → ℤ) (x : ℤ) :
    MixedQLowDatum ((Fin A → Bool) × ↥(mixedQDisc sh ε N)) (Fin A → Bool) where
  retOff := fun σ => (((D.P sh.g₀ 0).eval (z σ : ℝ)) - (D.P sh.g₀ 0).eval (z (fun _ => false) : ℝ)) /
    (mixedQTstar sh.q sh.s ε N : ℝ)
  origin := ((D.P sh.g₀ 0).eval (z (fun _ => false) : ℝ) + (D.slope x sh.g₀ : ℝ)) /
    (mixedQTstar sh.q sh.s ε N : ℝ)
  slope := (D.slope x sh.g₀ : ℝ) / (mixedQTstar sh.q sh.s ε N : ℝ)
  discOff := fun κ => ((D.P (κ.2 : Fin sh.ng × ℕ).1 0).eval (z κ.1 : ℝ) +
    (D.slope x (κ.2 : Fin sh.ng × ℕ).1 : ℝ)) / (mixedQRadix sh.q ε N : ℝ) ^ (κ.2 : Fin sh.ng × ℕ).2
  discSlope := fun κ => (D.slope x (κ.2 : Fin sh.ng × ℕ).1 : ℝ) /
    (mixedQRadix sh.q ε N : ℝ) ^ (κ.2 : Fin sh.ng × ℕ).2

/-! ## 3. Splitting the products -/

/-- A uniform bound on `[1, T]` bounds the mean. -/
theorem mixedQ_cupMean_norm_le (T : ℕ) (f : ℤ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ T → ‖f n‖ ≤ c) : ‖cupMean T f‖ ≤ c := by
  unfold cupMean
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simpa using hc
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ n ∈ Finset.Icc 1 T, f (n : ℤ)‖ ≤ T * c := by
    calc ‖∑ n ∈ Finset.Icc 1 T, f (n : ℤ)‖ ≤ ∑ n ∈ Finset.Icc 1 T, ‖f (n : ℤ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 T, c := Finset.sum_le_sum fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn; exact hf n h1 h2
      _ = T * c := by simp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [inv_mul_le_iff₀ hT']
  exact h

/-- The products over the lower pairs: the retained pair `(g, h_*)` and the discarded pairs. -/
theorem mixedQ_prod_split (sh : MixedQShape) (ε N : ℝ) {A : ℕ}
    (hstar1 : 1 ≤ mixedQHstar sh.q sh.s ε N)
    (hstarH : mixedQHstar sh.q sh.s ε N ≤ mixedQH1 sh.q sh.s ε N)
    (f : (Fin A → Bool) → Fin sh.ng → ℕ → ℂ) :
    ∏ σ, ∏ i, ∏ u ∈ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N), f σ i u =
      (∏ σ, f σ sh.g₀ (mixedQHstar sh.q sh.s ε N)) *
        ∏ κ : (Fin A → Bool) × ↥(mixedQDisc sh ε N),
          f κ.1 (κ.2 : Fin sh.ng × ℕ).1 (κ.2 : Fin sh.ng × ℕ).2 := by
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hmem : (sh.g₀, mixedQHstar sh.q sh.s ε N) ∈
      (Finset.univ ×ˢ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N) : Finset (Fin sh.ng × ℕ)) := by
    simp [hstar1, hstarH]
  rw [← Finset.prod_product (s := Finset.univ) (f := fun p : Fin sh.ng × ℕ => f σ p.1 p.2),
    ← Finset.mul_prod_erase _ _ hmem]
  congr 1
  rw [← Finset.prod_coe_sort]
  rfl

/-- The lower factors of case Q at the cube vertices split into the Zeckendorf part and the
ordinary windows (with the signed weights of the vertices). -/
theorem mixedQ_lower_factor_split (sh : MixedQShape) (ε N α : ℝ) (G : Fin sh.ng → ℝ → ℂ) {A : ℕ} (arg : (Fin A → Bool) → Fin sh.ng → ℝ) :
    ∏ σ, cupConj σ (∏ i, ∏ j : Fin 1, mixedQLower sh ε N α G i j (arg σ i)) =
      (∏ σ, ∏ i, cupConj σ (G i (arg σ i))) *
        ∏ σ, ∏ i, ∏ u ∈ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N),
          digitWindow sh.q (mixedQRadix sh.q ε N)
            (fun n => (n : ℝ) * (mixedQSgn σ * (ccharSign i * α)))
            (arg σ i / (mixedQRadix sh.q ε N : ℝ) ^ u) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [cloc_cupConj_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_one, mixedQLower, mixedQ_cupConj_mul, cloc_cupConj_prod]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  exact mixedQ_cupConj_digitWindow σ _ _ _ _

/-- One ordinary lower window under the exact congruence `cllt:jointlow`: `Q^u ∣ M_b`. -/
theorem mixedQ_window_congr (sh : MixedQShape) (ε N : ℝ) (w : ℕ → ℝ) (v v' Ω : ℝ) (k t : ℤ)
    (u : ℕ) (hu : u ≤ mixedQH1 sh.q sh.s ε N)
    (h : v' = v + Ω * ((t : ℝ) + 1) + (k : ℝ) * (mixedQMb sh.q sh.s ε N : ℝ)) :
    digitWindow sh.q (mixedQRadix sh.q ε N) w (v' / (mixedQRadix sh.q ε N : ℝ) ^ u) =
      digitWindow sh.q (mixedQRadix sh.q ε N) w
        ((v + Ω) / (mixedQRadix sh.q ε N : ℝ) ^ u +
          Ω / (mixedQRadix sh.q ε N : ℝ) ^ u * (t : ℝ)) := by
  have hQ0 : (0 : ℝ) < (mixedQRadix sh.q ε N : ℝ) := by
    unfold mixedQRadix; have := sh.q_ge; positivity
  have hpow : (mixedQMb sh.q sh.s ε N : ℝ) =
      (mixedQRadix sh.q ε N : ℝ) ^ u * (mixedQRadix sh.q ε N : ℝ) ^ (mixedQH1 sh.q sh.s ε N - u) := by
    unfold mixedQMb
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hu]
  have e : v' / (mixedQRadix sh.q ε N : ℝ) ^ u =
      ((v + Ω) / (mixedQRadix sh.q ε N : ℝ) ^ u + Ω / (mixedQRadix sh.q ε N : ℝ) ^ u * (t : ℝ)) +
        ((k * (mixedQRadix sh.q ε N : ℤ) ^ (mixedQH1 sh.q sh.s ε N - u) : ℤ) : ℝ) := by
    rw [h, hpow]
    push_cast
    field_simp
    ring
  unfold digitWindow
  rw [e, windowReadout_add_int]

/-! ## 4. The lower mean at one point of the history -/

/-- Paper: `cllt:mixed-tests`, "Affine relations and inactive lower windows", case Q, and
Table `cllt:upper-parameter-table`, "Enlarged arguments": at cube vertices `z_σ ≡ x (mod R_0)`,
`|z_σ| ≤ 2N²`, the absolute lower mean of `c:upper-tree` with the lower factors of case Q is at
most the lower quantity of the integer-base lower selection of `mixedQLowOf` plus
`2^A n_g · 2 N^{-A_*}` (the smoothed Zeckendorf factors replaced by their values at `t = 0`,
then the exact congruence `cllt:jointlow`). -/
theorem mixedQ_lowerMean_le (sh : MixedQShape) (ε N α : ℝ) (hN : 0 < N) (D : MixedQDatum sh)
    {A : ℕ} (z : (Fin A → Bool) → ℤ) (x : ℤ) (G : Fin sh.ng → ℝ → ℂ)
    (hG : MixedQZeckSmooth sh.s N G)
    (hstar1 : 1 ≤ mixedQHstar sh.q sh.s ε N)
    (hstarH : mixedQHstar sh.q sh.s ε N ≤ mixedQH1 sh.q sh.s ε N)
    (hzeck : ∀ i j (z' t : ℤ), |(z' : ℝ)| ≤ 2 * N ^ 2 → |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) →
      distZ (mixedPhi * ((D.P i j).eval ((z' : ℝ) + (D.step : ℝ) * t) -
        (D.P i j).eval (z' : ℝ))) ≤ N ^ (-(2 * mixedAstar sh.s)))
    (hcongr : ∀ i j (z' : ℤ), |(z' : ℝ)| ≤ 2 * N ^ 2 →
      z' ≡ x [ZMOD (mixedQR0 sh.q sh.s ε N : ℤ)] →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) → ∃ k : ℤ,
        (D.P i j).eval ((z' : ℝ) + (D.step : ℝ) * t) =
          (D.P i j).eval (z' : ℝ) + (D.slope x i : ℝ) * t + (k : ℝ) * (mixedQMb sh.q sh.s ε N : ℝ))
    (hz : ∀ σ, |(z σ : ℝ)| ≤ 2 * N ^ 2)
    (hzx : ∀ σ, z σ ≡ x [ZMOD (mixedQR0 sh.q sh.s ε N : ℤ)]) :
    cupLowerMean (mixedQT sh.q ε N) D.step D.P (mixedQLower sh ε N α G) z ≤
      mixedQLowQuantity sh.q (mixedQRadix sh.q ε N) (mixedQT sh.q ε N) (mixedQRetW sh α)
          (mixedQDiscW sh ε N α) (mixedQLowOf sh ε N D z x) +
        ((2 ^ A * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s)) := by
  classical
  set T := mixedQT sh.q ε N with hTdef
  set Q : ℕ := mixedQRadix sh.q ε N with hQdef
  set H1 := mixedQH1 sh.q sh.s ε N with hH1
  set hs := mixedQHstar sh.q sh.s ε N with hhs
  set err : ℝ := ((2 ^ A * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s)) with herr
  have herr0 : 0 ≤ err := by rw [herr]; positivity
  let arg : ℤ → (Fin A → Bool) → Fin sh.ng → ℝ := fun t σ i =>
    (D.P i 0).eval ((z σ : ℝ) + (D.step : ℝ) * t)
  let Gp : ℤ → ℂ := fun t => ∏ σ, ∏ i, cupConj σ (G i (arg t σ i))
  let Wd : ℤ → ℂ := fun t => ∏ σ, ∏ i, ∏ u ∈ Finset.Icc 1 H1,
    digitWindow sh.q Q (fun n => (n : ℝ) * (mixedQSgn σ * (ccharSign i * α)))
      (arg t σ i / (Q : ℝ) ^ u)
  have hsplit : ∀ t : ℤ, (∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j : Fin 1,
      mixedQLower sh ε N α G i j ((D.P i j).eval ((z σ : ℝ) + (D.step : ℝ) * t)))) =
      Gp t * Wd t := by
    intro t
    have := mixedQ_lower_factor_split sh ε N α G (A := A) (arg t)
    simp only [arg] at this
    rw [← this]
    refine Finset.prod_congr rfl fun σ _ => ?_
    congr 1
  -- the Zeckendorf factors move by at most `2 N^{-A_*}`
  have hWd1 : ∀ t, ‖Wd t‖ ≤ 1 := fun t => by
    simp only [Wd, norm_prod, norm_digitWindow, Finset.prod_const_one, le_refl]
  have hGi : ∀ i v, ‖G i v‖ ≤ 1 := fun i v => by
    obtain ⟨g, _, hg1, _, hgv⟩ := hG i
    rw [hgv]; exact hg1 _
  have hGp1 : ‖Gp 0‖ ≤ 1 := by
    simp only [Gp, norm_prod, mixedQ_norm_cupConj]
    exact Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      fun σ _ => Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hGi i _
  have hGstep : ∀ (t : ℤ), |(t : ℝ)| ≤ 3 * (T : ℝ) → ∀ σ i,
      ‖G i (arg t σ i) - G i (arg 0 σ i)‖ ≤ 2 * N ^ (-mixedAstar sh.s) := by
    intro t ht σ i
    obtain ⟨g, hper, _, hlip, hgv⟩ := hG i
    rw [hgv, hgv]
    have h1 := mixedQ_periodic_lipschitz hper hlip (mixedPhi * arg t σ i) (mixedPhi * arg 0 σ i)
    have h2 := hzeck i 0 (z σ) t (hz σ) ht
    have e0 : arg 0 σ i = (D.P i 0).eval (z σ : ℝ) := by simp [arg]
    rw [← mul_sub, e0] at h1
    rw [e0]
    refine h1.trans ?_
    have hA : N ^ mixedAstar sh.s * N ^ (-(2 * mixedAstar sh.s)) = N ^ (-mixedAstar sh.s) := by
      rw [← Real.rpow_add hN]; ring_nf
    have hpos : 0 ≤ N ^ mixedAstar sh.s := (Real.rpow_pos_of_pos hN _).le
    calc 2 * N ^ mixedAstar sh.s * distZ (mixedPhi * ((D.P i 0).eval ((z σ : ℝ) +
          (D.step : ℝ) * t) - (D.P i 0).eval (z σ : ℝ)))
        ≤ 2 * N ^ mixedAstar sh.s * N ^ (-(2 * mixedAstar sh.s)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * N ^ (-mixedAstar sh.s) := by rw [mul_assoc, hA]
  have hGp : ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (T : ℝ) → ‖Gp t - Gp 0‖ ≤ err := by
    intro t ht
    have e : ∀ t' : ℤ, Gp t' = ∏ p : (Fin A → Bool) × Fin sh.ng,
        cupConj p.1 (G p.2 (arg t' p.1 p.2)) := fun t' => by
      simp only [Gp]; rw [Fintype.prod_prod_type]
    rw [e, e]
    refine (mixedQ_norm_prod_sub_prod_le _ _ _ (fun p _ => by
      rw [mixedQ_norm_cupConj]; exact hGi _ _) (fun p _ => by
      rw [mixedQ_norm_cupConj]; exact hGi _ _)).trans ?_
    calc ∑ p : (Fin A → Bool) × Fin sh.ng, ‖cupConj p.1 (G p.2 (arg t p.1 p.2)) -
          cupConj p.1 (G p.2 (arg 0 p.1 p.2))‖
        ≤ ∑ _p : (Fin A → Bool) × Fin sh.ng, 2 * N ^ (-mixedAstar sh.s) :=
          Finset.sum_le_sum fun p _ => by
            rw [mixedQ_cupConj_sub, mixedQ_norm_cupConj]; exact hGstep t ht p.1 p.2
      _ = err := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, herr]
          simp [Fintype.card_prod, Fintype.card_bool]
  -- the mean
  have hT3 : ∀ n : ℕ, n ≤ T → |((n : ℤ) : ℝ)| ≤ 3 * (T : ℝ) := by
    intro n hn
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have : (n : ℝ) ≤ T := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hmean : ‖cupMean T (fun t => Gp t * Wd t)‖ ≤ ‖cupMean T Wd‖ + err := by
    have e : cupMean T (fun t => Gp t * Wd t) =
        Gp 0 * cupMean T Wd + cupMean T (fun t => (Gp t - Gp 0) * Wd t) := by
      have hx : ∀ n : ℤ, Gp n * Wd n = Gp 0 * Wd n + (Gp n - Gp 0) * Wd n := fun n => by ring
      unfold cupMean
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc ‖Gp 0‖ * ‖cupMean T Wd‖ ≤ 1 * ‖cupMean T Wd‖ :=
            mul_le_mul_of_nonneg_right hGp1 (norm_nonneg _)
        _ = _ := one_mul _
    · refine mixedQ_cupMean_norm_le T _ herr0 fun n _ hn => ?_
      rw [norm_mul]
      calc ‖Gp (n : ℤ) - Gp 0‖ * ‖Wd (n : ℤ)‖ ≤ err * 1 :=
            mul_le_mul (hGp n (hT3 n hn)) (hWd1 _) (norm_nonneg _) herr0
        _ = err := mul_one _
  -- the ordinary windows under the congruence
  have hWd : cupMean T Wd = intervalMean 0 T (fun t =>
      (∏ σ, digitWindow sh.q Q (mixedQRetW sh α σ)
        ((mixedQLowOf sh ε N D z x).origin + (mixedQLowOf sh ε N D z x).slope * (t : ℝ) +
          (mixedQLowOf sh ε N D z x).retOff σ)) *
      ∏ κ, digitWindow sh.q Q (mixedQDiscW sh ε N α κ)
        ((mixedQLowOf sh ε N D z x).discOff κ + (mixedQLowOf sh ε N D z x).discSlope κ * (t : ℝ))) := by
    rw [mixedQ_cupMean_eq]
    unfold intervalMean intervalSum
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnT : n + 1 ≤ T := Finset.mem_range.1 hn
    simp only [zero_add]
    -- each window
    have hw : ∀ σ i u, u ∈ Finset.Icc 1 H1 →
        digitWindow sh.q Q (fun m => (m : ℝ) * (mixedQSgn σ * (ccharSign i * α)))
          (arg ((n : ℤ) + 1) σ i / (Q : ℝ) ^ u) =
        digitWindow sh.q Q (fun m => (m : ℝ) * (mixedQSgn σ * (ccharSign i * α)))
          (((D.P i 0).eval (z σ : ℝ) + (D.slope x i : ℝ)) / (Q : ℝ) ^ u +
            (D.slope x i : ℝ) / (Q : ℝ) ^ u * ((n : ℤ) : ℝ)) := by
      intro σ i u hu
      have ht : |(((n : ℤ) + 1 : ℤ) : ℝ)| ≤ 3 * (T : ℝ) := by
        have := hT3 (n + 1) hnT; push_cast at this ⊢; exact this
      obtain ⟨k, hk⟩ := hcongr i 0 (z σ) (hz σ) (hzx σ) ((n : ℤ) + 1) ht
      refine mixedQ_window_congr sh ε N _ _ _ _ k (n : ℤ) u (Finset.mem_Icc.1 hu).2 ?_
      simp only [arg]
      rw [hk]
      push_cast
      ring
    have hW : Wd ((n : ℤ) + 1) = ∏ σ, ∏ i, ∏ u ∈ Finset.Icc 1 H1,
        digitWindow sh.q Q (fun m => (m : ℝ) * (mixedQSgn σ * (ccharSign i * α)))
          (((D.P i 0).eval (z σ : ℝ) + (D.slope x i : ℝ)) / (Q : ℝ) ^ u +
            (D.slope x i : ℝ) / (Q : ℝ) ^ u * ((n : ℤ) : ℝ)) := by
      simp only [Wd]
      refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ =>
        Finset.prod_congr rfl fun u hu => hw σ i u hu
    rw [hW, mixedQ_prod_split sh ε N hstar1 hstarH]
    congr 1
    refine Finset.prod_congr rfl fun σ _ => ?_
    unfold mixedQRetW
    congr 1
    simp only [mixedQLowOf, mixedQTstar]
    rw [← hhs, ← hQdef]
    push_cast
    ring
  -- conclusion
  unfold cupLowerMean
  have e2 : (fun t : ℤ => ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j : Fin 1,
      mixedQLower sh ε N α G i j ((D.P i j).eval ((z σ : ℝ) + (D.step : ℝ) * t)))) =
      fun t => Gp t * Wd t := funext hsplit
  rw [e2]
  refine hmean.trans (le_of_eq ?_)
  rw [hWd]
  rfl

end GelfondSarnak.LocalLaws
