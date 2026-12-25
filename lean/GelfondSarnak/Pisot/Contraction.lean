import GelfondSarnak.Pisot.ChangeAvg

/-!
# Strict contraction of class averages (Appendix E, Lemma `d:pisot-trial`, "Strict contraction")

"If the class average had norm one, equality in the triangle inequality for unitary images would
force a common unit image fixed by all these quotients, impossible on `𝓗`. There are finitely many
classes and entrances; allow all scalar phases subject only to the equal ratios just used. This is
a compact set and the norm is continuously strictly below one on it. Its maximum gives
`1 − ε₁`, uniformly in `θ, k`."

* `norm_sum_sq_add_half`: `‖∑ x_i‖² + ½ ∑_{i,j} ‖x_i − x_j‖² = |ι| ∑ ‖x_i‖²` (the quantitative
  form of equality in the triangle inequality in an inner product space).
* `exists_contraction`: for a compact set `Λ` of families `(A_i)_{i < P}` of operators that are
  isometric on a finite-dimensional subspace `W` and separate every nonzero vector of `W`
  (`A_i v ≠ A_j v` for some `i, j`), there is `ε₁ > 0` with `‖P⁻¹ ∑ A_i v‖ ≤ (1 − ε₁)‖v‖` on `W`,
  for every family in `Λ`.
* `eq_zero_of_fixed_perpInv`: a vector of `W = (𝓗 ⊗ ℂ^{V₂})` fixed by a group containing `K`
  acting on the first factor vanishes (the separation hypothesis of `exists_contraction` for the
  trial unitaries), in the concrete model of functions on `V₀ × V₂`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset RCLike

noncomputable section

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped InnerProductSpace

/-- `‖∑ x_i‖² + ½ ∑_{i,j} ‖x_i − x_j‖² = |ι| ∑ ‖x_i‖²`. -/
theorem norm_sum_sq_add_half {ι : Type*} [Fintype ι] (x : ι → E) :
    ‖∑ i, x i‖ ^ 2 + (1 / 2) * ∑ i, ∑ j, ‖x i - x j‖ ^ 2 =
      (Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i, x i‖ ^ 2 = ∑ i, ∑ j, re ⟪x i, x j⟫_ℂ := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
  have h2 : ∀ i j, ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - 2 * re ⟪x i, x j⟫_ℂ + ‖x j‖ ^ 2 :=
    fun i j => @norm_sub_sq ℂ _ _ _ _ (x i) (x j)
  have h3 : ∑ i, ∑ j, ‖x i - x j‖ ^ 2 = 2 * ((Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2) -
      2 * ∑ i, ∑ j, re ⟪x i, x j⟫_ℂ := by
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h1, h3]
  ring

/-- Paper, Appendix E, Lemma `d:pisot-trial` ("Strict contraction"): for a compact set `Λ` of
families `(A_i)_{i < P}` of operators that are isometric on a finite-dimensional subspace `W` and
separate every nonzero vector of `W`, the class
averages have norm at most `1 − ε₁` on `W`, uniformly on `Λ`. -/
theorem exists_contraction {P : ℕ} (hP : 0 < P) (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (Λ : Set (Fin P → E →L[ℂ] E)) (hΛ : IsCompact Λ)
    (hiso : ∀ A ∈ Λ, ∀ i, ∀ v ∈ W, ‖A i v‖ = ‖v‖)
    (hsep : ∀ A ∈ Λ, ∀ v ∈ W, v ≠ 0 → ∃ i j, A i v ≠ A j v) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧ ∀ A ∈ Λ, ∀ v ∈ W,
      ‖((P : ℂ))⁻¹ • ∑ i, A i v‖ ≤ (1 - ε₁) * ‖v‖ := by
  classical
  set F : (Fin P → E →L[ℂ] E) × W → ℝ :=
    fun p => ∑ i, ∑ j, ‖p.1 i (p.2 : E) - p.1 j (p.2 : E)‖ ^ 2 with hF
  have hev : ∀ k : Fin P, Continuous fun p : (Fin P → E →L[ℂ] E) × W => p.1 k (p.2 : E) := by
    intro k
    exact ((continuous_apply k).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((hev i).sub (hev j)).norm.pow 2
  set Ks := Λ ×ˢ Metric.sphere (0 : W) 1 with hKs
  have hKc : IsCompact Ks := hΛ.prod (isCompact_sphere 0 1)
  have hFpos : ∀ p ∈ Ks, 0 < F p := by
    intro p hp
    obtain ⟨hA, hw⟩ := hp
    have hw1 : ‖p.2‖ = 1 := by simpa using hw
    have hw0 : (p.2 : E) ≠ 0 := by
      intro h
      have : ‖p.2‖ = 0 := by
        change ‖(p.2 : E)‖ = 0
        rw [h, norm_zero]
      linarith
    obtain ⟨i, j, hij⟩ := hsep p.1 hA p.2 p.2.2 hw0
    have hpos : 0 < ‖p.1 i (p.2 : E) - p.1 j (p.2 : E)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hij)) 2
    have hnn : ∀ i' j' : Fin P, 0 ≤ ‖p.1 i' (p.2 : E) - p.1 j' (p.2 : E)‖ ^ 2 :=
      fun _ _ => by positivity
    calc (0 : ℝ) < ‖p.1 i (p.2 : E) - p.1 j (p.2 : E)‖ ^ 2 := hpos
      _ ≤ ∑ j', ‖p.1 i (p.2 : E) - p.1 j' (p.2 : E)‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖p.1 i (p.2 : E) - p.1 j' (p.2 : E)‖ ^ 2)
            (fun j' _ => hnn i j') (Finset.mem_univ j)
      _ ≤ F p := Finset.single_le_sum
            (f := fun i' => ∑ j', ‖p.1 i' (p.2 : E) - p.1 j' (p.2 : E)‖ ^ 2)
            (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Ks, c ≤ F p := by
    rcases Ks.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact absurd hp (Set.notMem_empty p)⟩
    obtain ⟨p0, hp0, hmin⟩ := hKc.exists_isMinOn hne hFc.continuousOn
    exact ⟨F p0, hFpos p0 hp0, fun p hp => hmin hp⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  set ε₁ : ℝ := min (c / (4 * (P : ℝ) ^ 2)) (1 / 2) with hε₁
  have hε0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε2 : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hεc : ε₁ ≤ c / (4 * (P : ℝ) ^ 2) := min_le_left _ _
  refine ⟨ε₁, hε0, hε2, fun A hA v hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- the normalized vector
  set r : ℝ := ‖v‖⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hvpos
  set w : W := ⟨(r : ℂ) • v, W.smul_mem _ hv⟩ with hw
  have hwn : ‖w‖ = 1 := by
    change ‖(r : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hr,
      inv_mul_cancel₀ hvpos.ne']
  have hFw := hc (A, w) ⟨hA, by simpa using hwn⟩
  have hscale : F (A, w) = r ^ 2 * ∑ i, ∑ j, ‖A i v - A j v‖ ^ 2 := by
    simp only [hF, hw]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, mul_pow]
  -- the separation sum is at least `c ‖v‖²`
  have hsum : c * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i v - A j v‖ ^ 2 := by
    rw [hscale] at hFw
    have hr2 : r ^ 2 * ‖v‖ ^ 2 = 1 := by
      rw [hr, inv_pow, inv_mul_cancel₀ (pow_pos hvpos 2).ne']
    have := mul_le_mul_of_nonneg_right hFw (sq_nonneg ‖v‖)
    calc c * ‖v‖ ^ 2 ≤ r ^ 2 * (∑ i, ∑ j, ‖A i v - A j v‖ ^ 2) * ‖v‖ ^ 2 := this
      _ = (r ^ 2 * ‖v‖ ^ 2) * ∑ i, ∑ j, ‖A i v - A j v‖ ^ 2 := by ring
      _ = ∑ i, ∑ j, ‖A i v - A j v‖ ^ 2 := by rw [hr2, one_mul]
  -- the identity
  have hid := norm_sum_sq_add_half (fun i => A i v)
  simp only [Fintype.card_fin] at hid
  have hiso' : ∑ i : Fin P, ‖A i v‖ ^ 2 = (P : ℝ) * ‖v‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [hiso A hA i v hv], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hiso'] at hid
  have hsq : ‖∑ i, A i v‖ ^ 2 ≤ (P : ℝ) ^ 2 * ‖v‖ ^ 2 - c / 2 * ‖v‖ ^ 2 := by
    nlinarith
  have hnorm : ‖((P : ℂ))⁻¹ • ∑ i, A i v‖ = (P : ℝ)⁻¹ * ‖∑ i, A i v‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
  rw [hnorm]
  have hlhs0 : 0 ≤ (P : ℝ)⁻¹ * ‖∑ i, A i v‖ := by positivity
  have hrhs0 : 0 ≤ (1 - ε₁) * ‖v‖ := by
    have : 0 ≤ 1 - ε₁ := by linarith
    positivity
  rw [← pow_le_pow_iff_left₀ hlhs0 hrhs0 (two_ne_zero)]
  have hP2 : 0 < (P : ℝ) ^ 2 := by positivity
  have hstep : ((P : ℝ)⁻¹ * ‖∑ i, A i v‖) ^ 2 ≤ (1 - c / (2 * (P : ℝ) ^ 2)) * ‖v‖ ^ 2 := by
    rw [mul_pow, inv_pow]
    rw [inv_mul_le_iff₀ hP2]
    calc ‖∑ i, A i v‖ ^ 2 ≤ (P : ℝ) ^ 2 * ‖v‖ ^ 2 - c / 2 * ‖v‖ ^ 2 := hsq
      _ = (P : ℝ) ^ 2 * ((1 - c / (2 * (P : ℝ) ^ 2)) * ‖v‖ ^ 2) := by
          field_simp
  have hε4 : 2 * ε₁ ≤ c / (2 * (P : ℝ) ^ 2) := by
    have : c / (2 * (P : ℝ) ^ 2) = 2 * (c / (4 * (P : ℝ) ^ 2)) := by
      field_simp; ring
    rw [this]; linarith
  calc ((P : ℝ)⁻¹ * ‖∑ i, A i v‖) ^ 2 ≤ (1 - c / (2 * (P : ℝ) ^ 2)) * ‖v‖ ^ 2 := hstep
    _ ≤ (1 - ε₁) ^ 2 * ‖v‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith
    _ = ((1 - ε₁) * ‖v‖) ^ 2 := by ring

end Contraction


section Fixed

variable {V V₂ : Type*} [Fintype V] [Fintype V₂]

/-- The concrete model of `𝓗 ⊗ ℂ^{V₂}`, `𝓗 = ((ℂ^{V})^K)^⊥`: functions on `V × V₂` whose every
column is orthogonal to the `K`-invariant functions on `V`. -/
def perpInv (K : Subgroup (Equiv.Perm V)) : Set (V × V₂ → ℂ) :=
  {f | ∀ y : V₂, ∀ h : V → ℂ, (∀ k ∈ K, ∀ x, h (k x) = h x) → ∑ x, star (h x) * f (x, y) = 0}

/-- Paper, Appendix E, Lemma `d:pisot-trial` ("impossible on `𝓗`"): a vector of
`𝓗 ⊗ ℂ^{V₂}` fixed, in the first factor, by a set of permutations generating a group containing
`K` vanishes. -/
theorem eq_zero_of_fixed_perpInv (K : Subgroup (Equiv.Perm V)) (Sg : Set (Equiv.Perm V))
    (hKS : K ≤ Subgroup.closure Sg) {f : V × V₂ → ℂ} (hf : f ∈ perpInv K)
    (hfix : ∀ s ∈ Sg, ∀ x y, f (s x, y) = f (x, y)) : f = 0 := by
  classical
  have hcl : ∀ σ ∈ Subgroup.closure Sg, ∀ x y, f (σ x, y) = f (x, y) := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem s hs => exact hfix s hs
    | one => intro x y; rfl
    | mul a b _ _ ha hb => intro x y; rw [Equiv.Perm.mul_apply, ha, hb]
    | inv a _ ha =>
      intro x y
      have := ha (a⁻¹ x) y
      rw [show a (a⁻¹ x) = x by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]] at this
      exact this.symm
  funext ⟨x0, y⟩
  have hK : ∀ k ∈ K, ∀ x, (fun x => f (x, y)) (k x) = (fun x => f (x, y)) x :=
    fun k hk x => hcl k (hKS hk) x y
  have h0 := hf y (fun x => f (x, y)) hK
  have hsq : ∀ x, star (f (x, y)) * f (x, y) = ((‖f (x, y)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; ring
  simp only [hsq] at h0
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h0
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖f (x, y)‖)).1 h0 x0
    (Finset.mem_univ _)
  have : ‖f (x0, y)‖ = 0 := by
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hx
    exact this
  simpa using this

end Fixed

end

end GelfondSarnak.Pisot
