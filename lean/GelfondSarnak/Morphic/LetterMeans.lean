import GelfondSarnak.Morphic.GrowthTypes

/-!
# Limiting means of complete words (`d:word-growth-type`, letter-sum part)

Paper, Appendix E, equation `d:word-growth-type`: `(M^j v)_a / L_j(a) → m_a`. "Domination by
`M^j u` bounds the degree of the letter-sum polynomial and proves the second limit."

Here: the real (imaginary) part `f` of the letter sums `S_j(a) = ∑ U_j(a)` satisfies the same
incidence recurrence and `|f| ≤ L`. Then `g = 2L + f` is positive with `L ≤ g ≤ 3L`, so it has a
growth type (`exists_growthLim_gen`), which must be the type of `L`; hence `f/L` converges.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- Growth types are unique. -/
theorem GrowthLim.type_unique {F : ℕ → ℝ} {d d' : ℕ} {lam lam' c c' : ℝ}
    (h : GrowthLim F d lam c) (h' : GrowthLim F d' lam' c') (hlam : 0 < lam) (hlam' : 0 < lam')
    (hc : c ≠ 0) (hc' : c' ≠ 0) : lam = lam' ∧ d = d' := by
  rcases lt_trichotomy lam lam' with hl | rfl | hl
  · exact absurd (tendsto_nhds_unique h' (h.lower hlam (Or.inl hl))) hc'
  · rcases lt_trichotomy d d' with hd | rfl | hd
    · exact absurd (tendsto_nhds_unique h' (h.lower hlam (Or.inr ⟨rfl, hd⟩))) hc'
    · exact ⟨rfl, rfl⟩
    · exact absurd (tendsto_nhds_unique h (h'.lower hlam' (Or.inr ⟨rfl, hd⟩))) hc
  · exact absurd (tendsto_nhds_unique h (h'.lower hlam' (Or.inl hl))) hc

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- The letter sum `S_j(a) = ∑ U_j(a)` of a complete word. -/
def tileTotal (Q : MorphicPresentation) (j : ℕ) (a : Q.Letter) : ℂ := (Q.tile j a).sum

theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem norm_list_sum_le_length (l : List ℂ) (h : ∀ z ∈ l, ‖z‖ ≤ 1) : ‖l.sum‖ ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons]
    push_cast
    have h1 := h x List.mem_cons_self
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem x hz)
    linarith [norm_add_le x l.sum]

theorem tileTotal_succ [DecidableEq Q.Letter] (j : ℕ) (b : Q.Letter) :
    Q.tileTotal (j + 1) b = ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℂ) * Q.tileTotal j c := by
  rw [tileTotal, tile_succ, list_sum_flatMap]
  exact (Finset.sum_list_map_count (Q.subst b) (Q.tileTotal j)).trans
    (Finset.sum_congr rfl fun c _ => by simp [nsmul_eq_mul])

theorem norm_tileTotal_le (hob : Q.OneBounded) (j : ℕ) (a : Q.Letter) :
    ‖Q.tileTotal j a‖ ≤ Q.tileLength j a :=
  norm_list_sum_le_length _ (mem_tile_norm_le Q hob j a)

/-- A real sequence obeying the incidence recurrence and dominated by the lengths has a limiting
ratio to the lengths. -/
theorem exists_ratio_lim [DecidableEq Q.Letter] (hPF : MorphicInputs.PerronPositive)
    (hne : Q.Nonerasing) (hcl : Q.OccurrenceClosed) (f : ℕ → Q.Letter → ℝ)
    (hfrec : ∀ j b, f (j + 1) b = ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℝ) * f j c)
    (hfle : ∀ j b, |f j b| ≤ Q.tileLength j b) (a : Q.Letter) :
    ∃ m : ℝ, Tendsto (fun j => f j a / Q.tileLength j a) atTop (𝓝 m) := by
  have hL1 : ∀ j b, (1 : ℝ) ≤ Q.tileLength j b := fun j b => by
    have := one_le_tileLength hne j b
    exact_mod_cast this
  set g : ℕ → Q.Letter → ℝ := fun j b => 2 * Q.tileLength j b + f j b with hg
  have hgpos : ∀ j b, 0 < g j b := fun j b => by
    have := hfle j b
    have := hL1 j b
    simp only [hg]
    linarith [neg_abs_le (f j b)]
  have hgrec : ∀ j b, g (j + 1) b =
      ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℝ) * g j c := by
    intro j b
    simp only [hg, mul_add, Finset.sum_add_distrib]
    rw [hfrec, tileLength_succ_sum j b _ fun c hc => List.mem_toFinset.mpr hc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  obtain ⟨lam, hlam, d, κ, hκ, hL⟩ := exists_growthLim hPF hne hcl a
  obtain ⟨lam', hlam', d', κ', hκ', hG⟩ := exists_growthLim_gen hPF hne.1 hcl g hgpos hgrec a
  -- the two types agree
  have hle1 : ∀ j, (Q.tileLength j a : ℝ) ≤ g j a := fun j => by
    have := hfle j a
    simp only [hg]
    linarith [neg_abs_le (f j a)]
  have hle3 : ∀ j, g j a ≤ 3 * Q.tileLength j a := fun j => by
    have := hfle j a
    simp only [hg]
    linarith [le_abs_self (f j a)]
  have hsame : lam = lam' ∧ d = d' := by
    rcases lt_trichotomy lam lam' with hl | rfl | hl
    · -- `g` would be negligible against itself
      exfalso
      have h0 := (hL.const_mul 3).lower (d' := d') hlam (Or.inl hl)
      have : κ' ≤ 0 := by
        refine le_of_tendsto_of_tendsto' hG h0 fun j => ?_
        exact div_le_div_of_nonneg_right (hle3 j) (by positivity)
      linarith
    · rcases lt_trichotomy d d' with hd | rfl | hd
      · exfalso
        have h0 := (hL.const_mul 3).lower hlam (Or.inr ⟨rfl, hd⟩)
        have : κ' ≤ 0 := by
          refine le_of_tendsto_of_tendsto' hG h0 fun j => ?_
          exact div_le_div_of_nonneg_right (hle3 j) (by positivity)
        linarith
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h0 := hG.lower hlam (Or.inr ⟨rfl, hd⟩)
        have : κ ≤ 0 := by
          refine le_of_tendsto_of_tendsto' hL h0 fun j => ?_
          exact div_le_div_of_nonneg_right (hle1 j) (by positivity)
        linarith
    · exfalso
      have h0 := hG.lower (d' := d) hlam' (Or.inl hl)
      have : κ ≤ 0 := by
        refine le_of_tendsto_of_tendsto' hL h0 fun j => ?_
        exact div_le_div_of_nonneg_right (hle1 j) (by positivity)
      linarith
  obtain ⟨rfl, rfl⟩ := hsame
  -- `f = g - 2L`
  have hf : GrowthLim (fun j => f j a) d lam (κ' - 2 * κ) := by
    have := hG.add (hL.const_mul (-2))
    rw [show κ' + -2 * κ = κ' - 2 * κ by ring] at this
    exact this.congr fun j => by simp only [hg]; ring
  refine ⟨(κ' - 2 * κ) / κ, ?_⟩
  have h := Filter.Tendsto.div hf hL hκ.ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have := hL1 j a
  simp only [Pi.div_apply]
  field_simp

/-- Paper, Appendix E, equation `d:word-growth-type`, letter-sum part: the means of the
complete words converge, `S_j(a)/L_j(a) → m_a`. -/
theorem exists_mean (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) (a : Q.Letter) :
    ∃ m : ℂ, Tendsto (fun j => Q.tileTotal j a / Q.tileLength j a) atTop (𝓝 m) := by
  classical
  have hrec : ∀ (F : ℂ → ℝ), (∀ x y, F (x + y) = F x + F y) → (∀ (n : ℕ) x, F (n * x) = n * F x) →
      ∀ j b, F (Q.tileTotal (j + 1) b) =
        ∑ c ∈ (Q.subst b).toFinset, ((Q.subst b).count c : ℝ) * F (Q.tileTotal j c) := by
    intro F hadd hmul j b
    rw [tileTotal_succ]
    induction (Q.subst b).toFinset using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := hadd 0 0
      simp at this
      exact this
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih, hmul]
  obtain ⟨mr, hmr⟩ := exists_ratio_lim hPF hne hcl (fun j b => (Q.tileTotal j b).re)
    (hrec Complex.re (fun x y => Complex.add_re x y) (fun n x => by simp))
    (fun j b => (Complex.abs_re_le_norm _).trans (norm_tileTotal_le hob j b)) a
  obtain ⟨mi, hmi⟩ := exists_ratio_lim hPF hne hcl (fun j b => (Q.tileTotal j b).im)
    (hrec Complex.im (fun x y => Complex.add_im x y) (fun n x => by simp))
    (fun j b => (Complex.abs_im_le_norm _).trans (norm_tileTotal_le hob j b)) a
  refine ⟨⟨mr, mi⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ((hmr.sub_const mr).abs.add (hmi.sub_const mi).abs)
  rw [sub_self, sub_self, abs_zero, add_zero] at h
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h
  have hL : (0 : ℝ) < Q.tileLength j a := by
    have := one_le_tileLength hne j a
    exact_mod_cast (show 0 < Q.tileLength j a by omega)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp [Complex.div_re, Complex.div_im]
  field_simp
