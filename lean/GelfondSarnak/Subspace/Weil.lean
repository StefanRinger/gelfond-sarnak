import GelfondSarnak.Subspace.Places

/-!
# Coordinate forms and their sum: Weil functions and general position

Paper, proof of Lemma `c:small-coefficients`: "In `k − 1` coordinates use the coordinate forms
and their sum; at each place omit a form with largest absolute value. The remaining forms are
independent." and "With coordinate forms alone [...]. At the selected archimedean place replace a
coordinate of largest modulus by the sum."

`csForm n : Fin (n + 2) → (Fin (n + 1) → K)`: the `n + 1` coordinate forms `X_i`
(`Fin.castSucc i`) and their sum `X_0 + ⋯ + X_n` (`Fin.last`). Any `n + 1` of them are linearly
independent, so every set of them is in general position (`generalPosition_csForm`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real Height

variable {K : Type*} [Field K] [NumberField K]

/-- The coordinate forms `X_0, …, X_n` and their sum. -/
def csForm (K : Type*) [Field K] (n : ℕ) (j : Fin (n + 2)) : Fin (n + 1) → K :=
  Fin.lastCases (motive := fun _ => Fin (n + 1) → K) 1 (fun i => Pi.single i 1) j

@[simp] theorem csForm_castSucc (n : ℕ) (i : Fin (n + 1)) :
    csForm K n i.castSucc = Pi.single i 1 := by
  simp [csForm]

@[simp] theorem csForm_last (n : ℕ) : csForm K n (Fin.last _) = 1 := by
  simp [csForm]

theorem csForm_ne_zero (n : ℕ) (j : Fin (n + 2)) : csForm K n j ≠ 0 := by
  induction j using Fin.lastCases with
  | last =>
    rw [csForm_last]
    intro h
    simpa using congrFun h 0
  | cast i =>
    rw [csForm_castSucc]
    intro h
    simpa using congrFun h i

/-- The `n + 2` forms are pairwise non-proportional when `n ≥ 1`. -/
theorem csForm_distinct {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 2)) (hij : i ≠ j) (c : K) :
    csForm K n i ≠ c • csForm K n j := by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast b =>
      rw [csForm_last, csForm_castSucc]
      intro h
      obtain ⟨b', hb'⟩ := exists_ne b
      have := congrFun h b'
      simp [hb'] at this
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      rw [csForm_last, csForm_castSucc]
      intro h
      obtain ⟨a', ha'⟩ := exists_ne a
      have h1 := congrFun h a
      have h2 := congrFun h a'
      simp [ha'] at h1 h2
      rw [← h1] at h2
      exact one_ne_zero h2.symm
    | cast b =>
      rw [csForm_castSucc, csForm_castSucc]
      intro h
      have hab : a ≠ b := fun h' => hij (by rw [h'])
      have := congrFun h a
      simp [hab] at this

theorem csForm_dotProduct_castSucc (n : ℕ) (i : Fin (n + 1)) (x : Fin (n + 1) → K) :
    csForm K n i.castSucc ⬝ᵥ x = x i := by
  rw [csForm_castSucc, single_dotProduct, one_mul]

theorem csForm_dotProduct_last (n : ℕ) (x : Fin (n + 1) → K) :
    csForm K n (Fin.last _) ⬝ᵥ x = ∑ i, x i := by
  rw [csForm_last, one_dotProduct]

/-- A vanishing combination of the `n + 2` forms with one zero coefficient is trivial. -/
theorem csForm_combination_eq_zero (n : ℕ) (G : Fin (n + 2) → K) (j0 : Fin (n + 2))
    (hj0 : G j0 = 0) (h : ∑ j, G j • csForm K n j = 0) : ∀ j, G j = 0 := by
  have hk : ∀ k : Fin (n + 1), G k.castSucc + G (Fin.last _) = 0 := by
    intro k
    have := congrFun h k
    simpa [Fin.sum_univ_castSucc, Finset.sum_apply, Pi.single_apply] using this
  have hlast : G (Fin.last _) = 0 := by
    induction j0 using Fin.lastCases with
    | last => exact hj0
    | cast k0 => have := hk k0; rw [hj0, zero_add] at this; exact this
  intro j
  induction j using Fin.lastCases with
  | last => exact hlast
  | cast k => have := hk k; rw [hlast, add_zero] at this; exact this

/-- Every family of the coordinate forms and their sum is in general position. -/
theorem generalPosition_csForm (n : ℕ) (J : Finset (Fin (n + 2))) :
    GeneralPosition (csForm K n) J := by
  intro s _ hs
  have hne : s ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ s := by
    by_contra hc
    push Not at hc
    exact hne (Finset.eq_univ_of_forall hc)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  classical
  let G : Fin (n + 2) → K := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0
  have hG : ∑ j, G j • csForm K n j = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · rw [← Finset.sum_coe_sort s]
      rw [← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [G, i.2]
    · intro j _ hj
      simp [G, hj]
  have hG0 := csForm_combination_eq_zero n G j0 (by simp [G, hj0]) hG
  intro i
  have := hG0 i
  simpa [G, i.2] using this

theorem placeNorm_csForm (v : Place K) (n : ℕ) (j : Fin (n + 2)) :
    placeNorm v (csForm K n j) = 1 := by
  apply le_antisymm
  · apply ciSup_le
    intro k
    induction j using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [csForm_castSucc]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
  · induction j using Fin.lastCases with
    | last =>
      have := le_placeNorm v (csForm K n (Fin.last _)) 0
      simpa using this
    | cast i =>
      have := le_placeNorm v (csForm K n i.castSucc) i
      simpa using this

theorem weil_csForm (v : Place K) (n : ℕ) (j : Fin (n + 2)) (x : Fin (n + 1) → K) :
    weil v (csForm K n j) x = log (placeNorm v x / placeAbs v (csForm K n j ⬝ᵥ x)) := by
  rw [weil, placeNorm_csForm, mul_one]

theorem weil_csForm_eq (v : Place K) (n : ℕ) (j : Fin (n + 2)) (x : Fin (n + 1) → K)
    (hx : x ≠ 0) (hj : csForm K n j ⬝ᵥ x ≠ 0) :
    weil v (csForm K n j) x = log (placeNorm v x) - log (placeAbs v (csForm K n j ⬝ᵥ x)) := by
  rw [weil_csForm, Real.log_div (placeNorm_pos v hx).ne' (placeAbs_pos v hj).ne']

theorem sum_weil_csForm_univ (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0)
    (hs : ∑ i, x i ≠ 0) :
    ∑ j, weil v (csForm K n j) x = ((n : ℝ) + 2) * log (placeNorm v x) -
      ∑ i, log (placeAbs v (x i)) - log (placeAbs v (∑ i, x i)) := by
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  rw [Fin.sum_univ_castSucc]
  rw [weil_csForm_eq v n _ x hx0 (by rw [csForm_dotProduct_last]; exact hs),
    csForm_dotProduct_last]
  have : ∀ i : Fin (n + 1), weil v (csForm K n i.castSucc) x =
      log (placeNorm v x) - log (placeAbs v (x i)) := by
    intro i
    rw [weil_csForm_eq v n _ x hx0 (by rw [csForm_dotProduct_castSucc]; exact hx i),
      csForm_dotProduct_castSucc]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem le_iSup_weil (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) (J : Finset (Fin (n + 2))) :
    ∑ j ∈ J, weil v (csForm K n j) x ≤
      ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
        ∑ j ∈ J.1, weil v (csForm K n j) x :=
  le_ciSup (f := fun J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J} =>
      ∑ j ∈ J.1, weil v (csForm K n j) x) (Set.finite_range _).bddAbove
    ⟨J, generalPosition_csForm n J⟩

theorem weil_csForm_castSucc (v : Place K) (n : ℕ) (i : Fin (n + 1)) (x : Fin (n + 1) → K) :
    weil v (csForm K n i.castSucc) x = log (placeNorm v x / placeAbs v (x i)) := by
  rw [weil_csForm, csForm_dotProduct_castSucc]

theorem weil_csForm_last (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) :
    weil v (csForm K n (Fin.last _)) x = log (placeNorm v x / placeAbs v (∑ i, x i)) := by
  rw [weil_csForm, csForm_dotProduct_last]

/-- Omitting a form of largest absolute value (proof of the vanishing-sum step). -/
theorem prox_omit (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0)
    (hs : ∑ i, x i ≠ 0) :
    ((n : ℝ) + 2) * log (placeNorm v x) - ∑ i, log (placeAbs v (x i)) -
        log (placeAbs v (∑ i, x i)) ≤
      ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
        ∑ j ∈ J.1, weil v (csForm K n j) x := by
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => placeAbs v (csForm K n j ⬝ᵥ x)) Finset.univ_nonempty
  refine le_trans ?_ (le_iSup_weil v n x (Finset.univ.erase j0))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_weil_csForm_univ v n x hx hs]
  have hne : csForm K n j0 ⬝ᵥ x ≠ 0 := by
    induction j0 using Fin.lastCases with
    | last => rw [csForm_dotProduct_last]; exact hs
    | cast i => rw [csForm_dotProduct_castSucc]; exact hx i
  rw [weil_csForm_eq v n j0 x hx0 hne]
  obtain ⟨k, hk⟩ := exists_placeNorm_eq v x
  have hle : placeNorm v x ≤ placeAbs v (csForm K n j0 ⬝ᵥ x) := by
    have := hj0 k.castSucc (Finset.mem_univ _)
    rw [csForm_dotProduct_castSucc, hk] at this
    exact this
  have := Real.log_le_log (placeNorm_pos v hx0) hle
  linarith

/-- The coordinate forms alone. -/
theorem prox_coord (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0) :
    ((n : ℝ) + 1) * log (placeNorm v x) - ∑ i, log (placeAbs v (x i)) ≤
      ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
        ∑ j ∈ J.1, weil v (csForm K n j) x := by
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  refine le_of_eq_of_le ?_ (le_iSup_weil v n x (Finset.univ.map Fin.castSuccEmb))
  rw [Finset.sum_map]
  have : ∀ i : Fin (n + 1), weil v (csForm K n (Fin.castSuccEmb i)) x =
      log (placeNorm v x) - log (placeAbs v (x i)) := by
    intro i
    rw [Fin.coe_castSuccEmb,
      weil_csForm_eq v n _ x hx0 (by rw [csForm_dotProduct_castSucc]; exact hx i),
      csForm_dotProduct_castSucc]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- A coordinate of largest absolute value replaced by the sum. -/
theorem prox_replace (v : Place K) (n : ℕ) (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0)
    (hs : ∑ i, x i ≠ 0) :
    ((n : ℝ) + 1) * log (placeNorm v x) - ∑ i, log (placeAbs v (x i)) +
        log (placeNorm v x / placeAbs v (∑ i, x i)) ≤
      ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
        ∑ j ∈ J.1, weil v (csForm K n j) x := by
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  obtain ⟨i0, hi0⟩ := exists_placeNorm_eq v x
  refine le_of_eq_of_le ?_ (le_iSup_weil v n x (Finset.univ.erase i0.castSucc))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_weil_csForm_univ v n x hx hs,
    weil_csForm_eq v n _ x hx0 (by rw [csForm_dotProduct_castSucc]; exact hx i0),
    csForm_dotProduct_castSucc, hi0,
    Real.log_div (placeNorm_pos v hx0).ne' (placeAbs_pos v hs).ne']
  ring

/-- A proper subspace lies in the kernel of a nonzero linear form. -/
theorem exists_dotProduct_eq_zero_of_ne_top {m : ℕ} (W : Submodule K (Fin m → K))
    (hW : W ≠ ⊤) : ∃ b : Fin m → K, b ≠ 0 ∧ ∀ x ∈ W, b ⬝ᵥ x = 0 := by
  obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  have key : ∀ x, f x = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun i => f fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro hb
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [key, hb, zero_dotProduct, LinearMap.zero_apply]
  · intro x hx
    rw [← key]
    exact hWf hx

end GelfondSarnak.Subspace
