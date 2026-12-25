import GelfondSarnak.PisotNumeration.CPrimLang

/-!
# Primitive progression means (`c:primitive-means`)

Paper, Lemma `c:primitive-means` ("Primitive progression means"), the statement behind
master:C (iii), "The progression-mean assumption holds for every fixed word-morphism image of
a point in a primitive substitution subshift, including erasing morphisms with infinite
output".

Proof structure (following the paper's proof):
* power normalization (`exists_sys`, file `CPrimNormal`);
* the residue-labelled substitution on pairs `(a, r)`, its root component and its primitivity
  (`CPrimSys.pres_primitive`, file `CPrimDecor`);
* uniform window frequencies of primitive nonerasing output systems, reusing Master D's
  boundary recursion (`cprim_window_band`, file `CPrimUniform`), hence uniform progression
  pattern frequencies of the reference words (`CPrimSys.band`);
* bounded gaps, infinite output and the language argument (`cprim_tendsto_outPrefix`,
  `cprim_occurrence`, file `CPrimLang`);
* here: cylinders as finite pattern sums (`cprim_sum_patterns`), the uniform Cauchy property
  of the restricted prefix means (`cprim_prefix_band`), the division by the actual progression
  count (`cprim_div_close`) and the final statement (`primitive_progression_means`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic GelfondSarnak.Automata

noncomputable section

/-- A cylinder sum on a progression as a finite sum of pattern counts. -/
theorem cprim_sum_patterns {B : Type*} {M K : ℕ} (F' : (Fin K → B) → ℂ) (Bs : Finset B)
    (X : List B) (hX : ∀ (m : ℕ) (hm : m < X.length), X[m] ∈ Bs) (x : ℕ → B) (s Y : ℕ)
    (hocc : ∀ i < Y + K, X[s + i]? = some (x i)) (r : ZMod M) :
    ∑ n ∈ Finset.range Y, progressionRestricted (fun n => F' fun i => x (n + i)) M r n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin K => Bs),
        F' p * (cprimCount X s Y p ((s : ZMod M) + r) : ℂ) := by
  classical
  have hwin : ∀ n i, n < Y → i < K → X[s + n + i]? = some (x (n + i)) := by
    intro n i hn hi
    rw [Nat.add_assoc]; exact hocc (n + i) (by omega)
  have hmaps : ∀ n ∈ Finset.range Y,
      (fun i : Fin K => x (n + i)) ∈ Fintype.piFinset (fun _ : Fin K => Bs) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (hwin n i hn i.2)
    rw [← heq]; exact hX _ hlt
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (Finset.sum_congr rfl (g := fun n : ℕ => if (n : ZMod M) = r then F' p else 0) ?_).trans ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    simp only [progressionRestricted, hn.2]
  · rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
    congr 2
    unfold cprimCount
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hn => ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by push_cast; rw [h2], fun i => ?_⟩
      rw [hwin n i hn i.2, ← h1]
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun i => ?_, ?_⟩
      · have := h2 i
        rw [hwin n i hn i.2, Option.some.injEq] at this
        exact this
      · push_cast at h1
        exact add_left_cancel h1

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type*}

/-- Paper, proof of c:primitive-means: the restricted prefix means
`(1/Y) ∑_{n < Y, n ≡ r (M)} F(T^n x)` are bounded and uniformly Cauchy, uniformly over all
points `v` of the subshift, all `x` in the orbit closure of `π(v)` and all classes `r`. -/
theorem cprim_prefix_band (τ : A → List A) (hτ : CPrimPrimitive τ) (π : A → List B)
    (hπ : ∃ c, π c ≠ []) (h : ℕ) (F : (Fin h → B) → ℂ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ Fb : ℝ, 0 ≤ Fb ∧ ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ v, CPrimSubshift τ v →
      ∀ w, CPrimIsOutput π v w → ∀ x, CPrimInOrbitClosure w x → ∀ (r : ZMod M) (Y Y' : ℕ),
        Y₀ ≤ Y → Y₀ ≤ Y' →
        ‖prefixMean (progressionRestricted (cprimCyl h F x) M r) Y'‖ ≤ Fb ∧
        ‖prefixMean (progressionRestricted (cprimCyl h F x) M r) Y -
          prefixMean (progressionRestricted (cprimCyl h F x) M r) Y'‖ ≤ ε := by
  classical
  have : NeZero M := ⟨by omega⟩
  by_cases hX : ∃ v, CPrimSubshift τ v
  swap
  · exact ⟨0, le_rfl, fun ε _ => ⟨1, le_rfl, fun v hv => absurd ⟨v, hv⟩ hX⟩⟩
  obtain ⟨v0, hv0⟩ := hX
  have hgrow : ∃ n a, 2 ≤ (cprimPow τ n a).length := by
    obtain ⟨n, a, hinf⟩ := hv0 0 2
    exact ⟨n, a, by have := hinf.length_le; rwa [cprimFactor_length] at this⟩
  obtain ⟨e, d, S, he, hσ, hρ⟩ := exists_sys τ hτ π hπ hgrow M
  set K := h + 1 with hK
  set F' : (Fin K → B) → ℂ := fun p => F fun i => p i.castSucc with hF'
  set Pat := Fintype.piFinset (fun _ : Fin K => S.Bs) with hPat
  set Fb : ℝ := ∑ p ∈ Pat, ‖F' p‖ with hFb
  have hFb0 : 0 ≤ Fb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨Fb, hFb0, fun ε hε => ?_⟩
  set ε0 := ε / (Fb + 1) with hε0
  have hε0p : 0 < ε0 := div_pos hε (by linarith)
  have hband : ∀ (p : Fin K → B) (c : ZMod M), ∃ H₀ : ℕ, ∃ lo : ℝ, ∀ j s Y : ℕ, H₀ ≤ Y →
      s + Y + K ≤ (S.X j).length → lo ≤ (cprimCount (S.X j) s Y p c : ℝ) / Y ∧
        (cprimCount (S.X j) s Y p c : ℝ) / Y ≤ lo + ε0 :=
    fun p c => S.band K (by omega) p c ε0 hε0p
  choose H0f lof hbf using hband
  set Y₀ := (Pat ×ˢ (Finset.univ : Finset (ZMod M))).sup (fun pc => H0f pc.1 pc.2) + 1 with hY₀
  refine ⟨Y₀, by omega, fun v hv w hw x hx r Y Y' hY hY' => ?_⟩
  have hlen := cprim_tendsto_outPrefix τ hτ π hπ v hv
  obtain ⟨j, s, hsL, hocc⟩ :=
    cprim_occurrence τ hτ π S e d he hσ hρ v hv hlen w hw x hx (max Y Y' + K)
  have hH0 : ∀ p ∈ Pat, ∀ c : ZMod M, H0f p c < Y₀ := by
    intro p hp c
    have hmem : (p, c) ∈ Pat ×ˢ (Finset.univ : Finset (ZMod M)) :=
      Finset.mem_product.mpr ⟨hp, Finset.mem_univ c⟩
    have := Finset.le_sup (f := fun pc : (Fin K → B) × ZMod M => H0f pc.1 pc.2) hmem
    simp only at this
    omega
  set c : ZMod M := (s : ZMod M) + r with hc
  -- the prefix mean as a pattern sum
  have key : ∀ Z, Z ≤ max Y Y' → 1 ≤ Z →
      prefixMean (progressionRestricted (cprimCyl h F x) M r) Z =
        ∑ p ∈ Pat, F' p * (((cprimCount (S.X j) s Z p c : ℝ) / Z : ℝ) : ℂ) := by
    intro Z hZ hZ1
    unfold prefixMean
    have hcyl : progressionRestricted (cprimCyl h F x) M r =
        progressionRestricted (fun n => F' fun i => x (n + i)) M r := rfl
    rw [hcyl, cprim_sum_patterns F' S.Bs (S.X j) (S.X_mem_Bs j) x s Z
      (fun i hi => hocc i (by omega)) r, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  have hq : ∀ p ∈ Pat, ∀ Z, Z ≤ max Y Y' → Y₀ ≤ Z →
      lof p c ≤ (cprimCount (S.X j) s Z p c : ℝ) / Z ∧
        (cprimCount (S.X j) s Z p c : ℝ) / Z ≤ lof p c + ε0 := by
    intro p hp Z hZ hZ0
    exact hbf p c j s Z (by have := hH0 p hp c; omega) (by omega)
  have hq1 : ∀ (p : Fin K → B) (Z : ℕ), 1 ≤ Z → (cprimCount (S.X j) s Z p c : ℝ) / Z ≤ 1 := by
    intro p Z hZ
    have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
    rw [div_le_one hZ']
    have : cprimCount (S.X j) s Z p c ≤ Z := by
      unfold cprimCount
      exact (Finset.card_filter_le _ _).trans (Finset.card_range Z).le
    exact_mod_cast this
  have hYm : Y ≤ max Y Y' := le_max_left _ _
  have hYm' : Y' ≤ max Y Y' := le_max_right _ _
  rw [key Y hYm (by omega), key Y' hYm' (by omega)]
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (hq1 p Y' (by omega))
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ Pat, ‖F' p * (((cprimCount (S.X j) s Y p c : ℝ) / Y : ℝ) : ℂ) -
          F' p * (((cprimCount (S.X j) s Y' p c : ℝ) / Y' : ℝ) : ℂ)‖
        ≤ ∑ p ∈ Pat, ‖F' p‖ * ε0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 := hq p hp Y hYm hY
          have h2 := hq p hp Y' hYm' hY'
          rw [abs_le]; constructor <;> linarith
      _ = Fb * ε0 := by rw [← Finset.sum_mul]
      _ ≤ ε := by
          rw [hε0, mul_div_assoc']
          rw [div_le_iff₀ (by linarith)]
          nlinarith

/-- Division of two nearby numbers by two nearby denominators. -/
theorem cprim_div_close (a a' b b' : ℂ) (β Fb η δ : ℝ) (hβ : 0 < β) (hδ : δ ≤ β / 2)
    (hb : ‖b - β‖ ≤ δ) (hb' : ‖b' - β‖ ≤ δ) (ha : ‖a - a'‖ ≤ η) (ha' : ‖a'‖ ≤ Fb) :
    ‖a / b - a' / b'‖ ≤ η * (2 / β) + Fb * (2 * δ) * (2 / β) ^ 2 := by
  have hnb : β / 2 ≤ ‖b‖ := by
    have := norm_sub_norm_le (β : ℂ) b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, norm_sub_rev] at this
    linarith
  have hnb' : β / 2 ≤ ‖b'‖ := by
    have := norm_sub_norm_le (β : ℂ) b'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, norm_sub_rev] at this
    linarith
  have hb0 : b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hnb)
  have hb0' : b' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hnb')
  have hid : a / b - a' / b' = (a - a') / b + a' * (b' - b) / (b * b') := by
    field_simp
    ring
  have hbb : ‖b' - b‖ ≤ 2 * δ := by
    calc ‖b' - b‖ = ‖(b' - β) - (b - β)‖ := by ring_nf
      _ ≤ ‖b' - β‖ + ‖b - β‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have hβ2 : 0 < β / 2 := by linarith
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    calc ‖a - a'‖ / ‖b‖ ≤ η / (β / 2) := by
          have hη : 0 ≤ η := (norm_nonneg _).trans ha
          exact div_le_div₀ hη ha hβ2 hnb
      _ = η * (2 / β) := by field_simp
  · rw [norm_div, norm_mul, norm_mul]
    have hFb : 0 ≤ Fb := (norm_nonneg _).trans ha'
    have hnum : ‖a'‖ * ‖b' - b‖ ≤ Fb * (2 * δ) :=
      mul_le_mul ha' hbb (norm_nonneg _) hFb
    have hden : β / 2 * (β / 2) ≤ ‖b‖ * ‖b'‖ := mul_le_mul hnb hnb' hβ2.le (norm_nonneg _)
    calc ‖a'‖ * ‖b' - b‖ / (‖b‖ * ‖b'‖) ≤ Fb * (2 * δ) / (β / 2 * (β / 2)) :=
          div_le_div₀ (mul_nonneg hFb (by linarith [(norm_nonneg _).trans hb])) hnum
            (by positivity) hden
      _ = Fb * (2 * δ) * (2 / β) ^ 2 := by field_simp

/-- Paper: c:primitive-means ("Primitive progression means"). Let `τ` be a primitive
substitution and `π` a word morphism, possibly erasing letters, which is not empty on every
letter. For every one-sided point `v` of the substitution subshift, `w = π(v)` is infinite;
every fixed cylinder applied to `T^n w` has an ordinary mean on every fixed arithmetic
progression `n ≡ r (mod M)`, `M ≥ 1`; and these progression averages have a uniform Cauchy
property over the orbit closure of `w` (the class `r` refers to the point `x` itself, so it is
adjusted under a shift). This is the progression-mean assumption of master:C (iii) for
word-morphism images of points of primitive substitution subshifts. -/
theorem primitive_progression_means : PrimitiveProgressionMeans := by
  intro A _ _ B τ hτ π hπ v hv
  have hlen := cprim_tendsto_outPrefix τ hτ π hπ v hv
  refine ⟨hlen, cprim_exists_output π hπ v hlen, fun w hw h F M hM => ?_⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨Fb, hFb, hband⟩ := cprim_prefix_band τ hτ π hπ h F M hM
  have hself : CPrimInOrbitClosure w w := fun Y => ⟨0, fun i _ => by simp⟩
  constructor
  · intro r
    have hc : CauchySeq (prefixMean (progressionRestricted (cprimCyl h F w) M r)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨Y₀, -, hY₀⟩ := hband (ε / 2) (half_pos hε)
      refine ⟨Y₀, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hY₀ v hv w hw w hself r n Y₀ hn le_rfl).2 (half_lt_self hε)
    obtain ⟨c, hcl⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨_, progressionMean_tendsto_of_prefix _ M r c hcl⟩
  · intro ε hε
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    set β : ℝ := (M : ℝ)⁻¹ with hβ
    have hβ0 : 0 < β := inv_pos.mpr hMpos
    set η : ℝ := ε * β / 4 with hη
    have hη0 : 0 < η := by positivity
    set δ : ℝ := min (β / 2) (ε * β ^ 2 / (16 * (Fb + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have hden : ∀ᶠ Y in atTop, ∀ r : ZMod M,
        ‖prefixMean (residueIndicator M r) Y - (β : ℂ)‖ ≤ δ := by
      rw [Filter.eventually_all]
      intro r
      have ht := tendsto_progression_density M r
      rw [← prefixMean_residueIndicator_fun] at ht
      have hβc : (β : ℂ) = (M : ℂ)⁻¹ := by rw [hβ]; push_cast; rfl
      rw [← hβc] at ht
      have := (Metric.tendsto_nhds.mp ht) δ hδ0
      filter_upwards [this] with Y hY
      rw [dist_eq_norm] at hY
      exact hY.le
    obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hden
    obtain ⟨Y₂, hY₂1, hY₂⟩ := hband η hη0
    refine ⟨max Y₁ Y₂, fun x hx r Y Y' hY hY' => ?_⟩
    have hYpos : 0 < Y := by have := le_of_max_le_right hY; omega
    have hYpos' : 0 < Y' := by have := le_of_max_le_right hY'; omega
    rw [progressionMean_eq_prefix_ratio _ M r Y hYpos,
      progressionMean_eq_prefix_ratio _ M r Y' hYpos']
    have hb := hY₂ v hv w hw x hx r Y Y' (le_of_max_le_right hY) (le_of_max_le_right hY')
    have h1 := cprim_div_close _ _ _ _ β Fb η δ hβ0 (min_le_left _ _)
      (hY₁ Y (le_of_max_le_left hY) r) (hY₁ Y' (le_of_max_le_left hY') r) hb.2 hb.1
    refine h1.trans ?_
    have e1 : η * (2 / β) = ε / 2 := by rw [hη]; field_simp; ring
    have e2 : Fb * (2 * δ) * (2 / β) ^ 2 ≤ ε / 2 := by
      have hδ2 : δ ≤ ε * β ^ 2 / (16 * (Fb + 1)) := min_le_right _ _
      have : Fb * (2 * δ) * (2 / β) ^ 2 = 8 * Fb * δ / β ^ 2 := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      have h3 : 8 * Fb * δ ≤ 8 * Fb * (ε * β ^ 2 / (16 * (Fb + 1))) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h4 : 8 * Fb * (ε * β ^ 2 / (16 * (Fb + 1))) ≤ ε / 2 * β ^ 2 := by
        rw [show 8 * Fb * (ε * β ^ 2 / (16 * (Fb + 1))) = (Fb / (Fb + 1)) * (ε / 2 * β ^ 2) by
          field_simp; ring]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one (by linarith)]; linarith
      linarith
    linarith

end

end GelfondSarnak.PisotNumeration
