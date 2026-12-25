import GelfondSarnak.PisotNumeration.CXFnbForms

/-!
# The slope tests with the negative target from the forms

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests":

* `cxfnb_form_entry`: the candidate forms have entries at most `2N^{10A_1}`;
* `cxfnb_slopeTests_of_forms`: at a scale where `c:pisot-separation`, the negative rows, the
  opposite-side, same-side and central rows are nonzero, every slope-test form is one of
  `cxfnbForms`, so `CXFnwSlopeTests` holds as soon as all these forms are `Q^{−10dF_1}`-far
  from `ℤ`;
* `cxfnb_slope_reduction`: the case-(B) reduction for small `ε` and large `N`, at every scale
  where the opposite-side rows are nonzero (`CXFnwSepOppAtScale`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cxfnb_single_norm {n m : ℕ} (j i : Fin n) (u : Fin m → ℤ) :
    ‖(Pi.single j u : Fin n → Fin m → ℤ) i‖ ≤ ‖u‖ := by
  by_cases h : i = j
  · subst h; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, norm_zero]; exact norm_nonneg _

theorem cxfnb_pair_norm {n m : ℕ} (j g i : Fin n) (u u' : Fin m → ℤ) :
    ‖(Pi.single j u + Pi.single g u' : Fin n → Fin m → ℤ) i‖ ≤ ‖u‖ + ‖u'‖ := by
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (cxfnb_single_norm _ _ _) (cxfnb_single_norm _ _ _))

/-- The candidate forms have entries at most `2N^{10A_1}`. -/
theorem cxfnb_form_entry (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1) (hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2))) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CSepAtScale β (1 : Fld β) ε N → ∀ (sh : CSampLocalShape β),
      ∀ f ∈ cxfnbCand sh ε N, ∀ i, (‖f i‖ : ℝ) ≤ 2 * N ^ (10 * csampA1 β) := by
  have hν := csep_nu_pos hP hd
  obtain ⟨N₁, hN₁⟩ := cxfnb_cnegW_entry hP hd hε hεF
  obtain ⟨N₂, hN₂⟩ := cxfnb_window_facts hP hd hε hεA 0
  refine ⟨max N₁ N₂, fun N hN hsc sh f hf i => ?_⟩
  have hneg := hN₁ N (le_trans (le_max_left _ _) hN)
  obtain ⟨-, -, -, -, -, -, hQ1, -, hN1⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  obtain ⟨-, -, -, -, h5⟩ := hsc
  set Q := csampQ β ε N with hQ
  set M₀ := csampM0 β ε N with hM₀
  set W := csampW β ε N with hW
  set B := N ^ (10 * csampA1 β) with hB
  have hB0 : 0 ≤ B := by positivity
  have hF0 : (0 : ℝ) ≤ Q ^ csampF1 β := by positivity
  have hbox : ∀ {n : ℕ} {k : Fin n → ℤ}, k ∈ csepBox n (csepBq β ε N) →
      (‖k‖ : ℝ) ≤ Q ^ csampF1 β := fun h => csep_norm_le_of_mem_box hF0 h
  have h0F : (‖(0 : Fin (dimP β) → ℤ)‖ : ℝ) ≤ Q ^ csampF1 β := by rw [norm_zero]; exact hF0
  have h0F' : (‖(0 : Fin (dimP β - 1) → ℤ)‖ : ℝ) ≤ Q ^ csampF1 β := by rw [norm_zero]; exact hF0
  -- the three kinds of rows
  have hc : ∀ k' ∈ csepBox (dimP β - 1) (csepBq β ε N),
      (‖((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k'‖ : ℝ) ≤ B := by
    intro k' hk'
    have := h5 0 0 (Nat.zero_le _) (Nat.zero_le _) k' 0 0 (hbox hk') h0F h0F
    simpa only [Matrix.zero_vecMul, add_zero] using this
  have hp : ∀ r, r ≤ csampH β ε N → ∀ k ∈ csepBox (dimP β) (csepBq β ε N),
      (‖k ᵥ* calgW (1 : Fld β) M₀ (r * W + csampU0 β ε N)‖ : ℝ) ≤ B := by
    intro r hr k hk
    have hb : r * W + csampU0 β ε N ≤ M₀ := by
      have h1 : r * W ≤ csampH β ε N * W := Nat.mul_le_mul_right _ hr
      have h2 : csampU0 β ε N ≤ W := Nat.div_le_self _ _
      show r * W + csampU0 β ε N ≤ (csampH β ε N + 2) * W
      nlinarith
    have := h5 _ 0 hb (Nat.zero_le _) 0 k 0 h0F' (hbox hk) h0F
    simpa only [smul_zero, zero_add, Matrix.zero_vecMul, add_zero] using this
  have hm : cxfnwM β ε N ≤ cnegHm β ε N := by
    unfold cxfnwM cnegHm
    have hx0 : 0 ≤ Real.logb (csampQ β ε N) N := Real.logb_nonneg hQ1 hN1
    have : Real.logb (csampQ β ε N) N / (5 * csampNu β) ≤
        Real.logb (csampQ β ε N) N / csampNu β :=
      div_le_div_of_nonneg_left hx0 hν (by linarith)
    have := Nat.ceil_mono this
    omega
  have hK : cxfnwK β ε N ≤ cnegHm β ε N * W := by
    unfold cxfnwK; rw [mul_comm]; exact Nat.mul_le_mul_right _ hm
  have hTop : cxfnwTop β ε N ≤ cnegHm β ε N * W := le_trans (Nat.sub_le _ _) hK
  have hStar : cxfnwStar β ε N ≤ cnegHm β ε N * W := le_trans (Nat.sub_le _ _) hK
  have hn : ∀ r ∈ cnegNegSet β ε N, r * W - csampU0 β ε N ≤ cnegHm β ε N * W := by
    intro r hr
    have := Nat.mul_le_mul_right W (Finset.mem_Ico.1 hr).2.le
    omega
  have hB2 : B ≤ 2 * B := by linarith
  -- the forms
  unfold cxfnbCand at hf
  simp only [Finset.mem_union] at hf
  rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf
  · obtain ⟨⟨j, k'⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    exact (cxfnb_single_norm _ _ _).trans ((hc k' (Finset.mem_product.1 hp').2).trans hB2)
  · obtain ⟨⟨j, r, k⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    simp only [Finset.mem_product, Finset.mem_range] at hp'
    exact (cxfnb_single_norm _ _ _).trans ((hp r (by omega) k hp'.2.2).trans hB2)
  · obtain ⟨⟨j, r, k⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    simp only [Finset.mem_product] at hp'
    exact (cxfnb_single_norm _ _ _).trans
      ((hneg _ (hn r hp'.2.1) k (hbox hp'.2.2)).trans hB2)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hf
    exact (cxfnb_single_norm _ _ _).trans ((hneg _ hTop k (hbox hk)).trans hB2)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hf
    exact (cxfnb_single_norm _ _ _).trans ((hneg _ hStar k (hbox hk)).trans hB2)
  · obtain ⟨⟨j, r, k, ℓ⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    simp only [Finset.mem_product, Finset.mem_range] at hp'
    refine (cxfnb_pair_norm _ _ _ _ _).trans ?_
    have := hp r (by omega) k hp'.2.2.1
    have := hneg _ hStar ℓ (hbox hp'.2.2.2)
    linarith
  · obtain ⟨⟨j, r, k, ℓ⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    simp only [Finset.mem_product] at hp'
    refine (cxfnb_pair_norm _ _ _ _ _).trans ?_
    have := hneg _ (hn r hp'.2.1) k (hbox hp'.2.2.1)
    have := hneg _ hStar ℓ (hbox hp'.2.2.2)
    linarith
  · obtain ⟨⟨j, k', ℓ⟩, hp', rfl⟩ := Finset.mem_image.1 hf
    simp only [Finset.mem_product] at hp'
    refine (cxfnb_pair_norm _ _ _ _ _).trans ?_
    have := hc k' hp'.2.1
    have := hneg _ hStar ℓ (hbox hp'.2.2)
    linarith

/-- Paper: c:negative-window, the slope tests with the negative target follow from finitely
many nonzero forms: at a scale where all the tested rows are nonzero, every slope-test form is
one of `cxfnbForms`. -/
theorem cxfnb_slopeTests_of_forms (hP : IsPisot β) (sh : CSampLocalShape β) {ε N : ℝ}
    (hsc : CSepAtScale β (1 : Fld β) ε N)
    (h1n : ∀ r ∈ cnegNegSet β ε N, ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) ≠ 0)
    (hrows : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
      k ᵥ* cnegW β (csampM0 β ε N) (cxfnwTop β ε N) ≠ 0 ∧
      k ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0)
    (hopp : CXFnwSepOppAtScale β ε N)
    (hsame : ∀ r ∈ cnegNegSet β ε N, r ≠ cxfnwR β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2 →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) +
          ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0)
    (hcent : ∀ k' : Fin (dimP β - 1) → ℤ, (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
          ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0)
    (hF : 200 * dimP β ≤ csampF1 β) (hF2 : 2 ≤ csampF1 β) (hη1 : csampEtaStar β ≤ 1)
    (V : Fin sh.ng → Fin (dimP β - 1) → ℝ)
    (hD : ∀ f ∈ cxfnbForms sh ε N,
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ distZ (csepFormVal f V)) :
    CXFnwSlopeTests β sh.g₀ ε N V := by
  obtain ⟨h1, -, -, hsz, -⟩ := hsc
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hQF : ∀ n : ℕ, n ≤ csampF1 β → Q ^ n ≤ Q ^ csampF1 β := fun n hn =>
    pow_le_pow_right₀ hQ1 hn
  have hη1' : Q ^ csampEtaStar β ≤ Q ^ 1 := by
    calc Q ^ csampEtaStar β ≤ Q ^ ((1 : ℕ) : ℝ) :=
          csep_rpow_mono hQ1 (by push_cast; exact hη1)
      _ = Q ^ 1 := Real.rpow_natCast Q 1
  have hηF : Q ^ csampEtaStar β ≤ Q ^ csampF1 β := hη1'.trans (hQF 1 (by omega))
  have hηd : Q ^ csampEtaStar β ≤ Q ^ (200 * dimP β) :=
    hη1'.trans (pow_le_pow_right₀ hQ1 (by have := calg_dimP_pos (β := β); omega))
  have hNne : ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (calgNβ_pos (by linarith [hP.2.1] : β ≠ 0)).ne')
  have hbox : ∀ {n : ℕ} {k : Fin n → ℤ}, (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      k ∈ csepBox n (csepBq β ε N) := fun h => csep_mem_box_of_norm h
  have hmem : ∀ f, f ∈ cxfnbCand sh ε N → f ≠ 0 → f ∈ cxfnbForms sh ε N :=
    fun f hf h0 => Finset.mem_filter.2 ⟨hf, h0⟩
  have hc : ∀ {f}, (f ∈ cxfnbF1 sh ε N ∨ f ∈ cxfnbF2 sh ε N ∨ f ∈ cxfnbF3 sh ε N ∨
      f ∈ cxfnbF4 sh ε N ∨ f ∈ cxfnbF5 sh ε N ∨ f ∈ cxfnbF6 sh ε N ∨ f ∈ cxfnbF7 sh ε N ∨
      f ∈ cxfnbF8 sh ε N) → f ∈ cxfnbCand sh ε N := by
    intro f hf
    unfold cxfnbCand
    simp only [Finset.mem_union]
    rcases hf with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hk hkQ
    have := hD _ (hmem _ (hc (Or.inl (Finset.mem_image.2
      ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hbox hkQ⟩, rfl⟩)))
      (csep_single_ne_zero _ (csep_nsmul_ne_zero hNne hk)))
    rwa [csep_formVal_single] at this
  · intro i r hr k hk hkQ
    have hr' := Finset.mem_Ioc.1 hr
    have hne := h1 _ (Or.inr (Or.inr ⟨r, hr'.1, hr'.2, rfl⟩)) k hk hkQ
    have := hD _ (hmem _ (hc (Or.inr (Or.inl (Finset.mem_image.2
      ⟨(i, r, k), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
        ⟨Finset.mem_range.2 (show r < csampH β ε N + 1 by omega), hbox (hkQ.trans (hQF _ hF))⟩⟩, rfl⟩))))
      (csep_single_ne_zero _ hne))
    rwa [csep_formVal_single] at this
  · intro i r hr k hk hkQ
    have hne := h1n r hr k hk hkQ
    have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inl (Finset.mem_image.2
      ⟨(i, r, k), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
        ⟨hr, hbox (hkQ.trans (hQF _ hF))⟩⟩, rfl⟩)))))
      (csep_single_ne_zero _ hne))
    rwa [csep_formVal_single] at this
  · intro k hk hkQ
    have hb := hbox (hkQ.trans (hQF _ hF))
    obtain ⟨hne1, hne2⟩ := hrows k hk hkQ
    constructor
    · have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image.2
        ⟨k, hb, rfl⟩)))))) (csep_single_ne_zero _ hne1))
      rwa [csep_formVal_single] at this
    · have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image.2
        ⟨k, hb, rfl⟩))))))) (csep_single_ne_zero _ hne2))
      rwa [csep_formVal_single] at this
  · intro i r hr k hk ℓ hℓ hℓQ
    have hkQ := hsz k hk
    have hr' := Finset.mem_Ioc.1 hr
    set u := k ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N)
    set u' := ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)
    have hu'0 : u' ≠ 0 := (hrows ℓ hℓ (hℓQ.trans hηd)).2
    have hne : (Pi.single i u + Pi.single sh.g₀ u' : Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        exact csep_single_ne_zero _ (hopp r hr k hk ℓ hℓ hℓQ)
      · exact csep_pair_ne_zero hig u hu'0
    have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Finset.mem_image.2 ⟨(i, r, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_range.2 (show r < csampH β ε N + 1 by omega), Finset.mem_product.2
          ⟨hbox (hkQ.trans (hQF 2 hF2)), hbox (hℓQ.trans hηF)⟩⟩⟩, rfl⟩)))))))) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this
  · intro i r hr k hk ℓ hℓ hℓQ
    have hkQ := hsz k hk
    have hr' := Finset.mem_filter.1 hr
    set u := k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N)
    set u' := ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)
    have hu'0 : u' ≠ 0 := (hrows ℓ hℓ (hℓQ.trans hηd)).2
    have hne : (Pi.single i u + Pi.single sh.g₀ u' : Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        exact csep_single_ne_zero _
          (hsame r hr'.1 (fun h => hr'.2 ⟨rfl, h⟩) k hk hkQ ℓ hℓ hℓQ)
      · exact csep_pair_ne_zero hig u hu'0
    have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Finset.mem_image.2 ⟨(i, r, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨hr'.1, Finset.mem_product.2
          ⟨hbox (hkQ.trans (hQF 2 hF2)), hbox (hℓQ.trans hηF)⟩⟩⟩, rfl⟩))))))))) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this
  · intro i k hk hkQ ℓ hℓ hℓQ
    set nc : ℤ := (calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)
    set u' := ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)
    have hne : (Pi.single i (nc • k) + Pi.single sh.g₀ u' :
        Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        exact csep_single_ne_zero _ (hcent k hkQ ℓ hℓ hℓQ)
      · rw [add_comm]
        exact csep_pair_ne_zero (Ne.symm hig) u' (csep_nsmul_ne_zero hNne hk)
    have := hD _ (hmem _ (hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Finset.mem_image.2 ⟨(i, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨hbox hkQ, hbox (hℓQ.trans hηF)⟩⟩, rfl⟩))))))))) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this

/-- Paper: c:negative-window, the slope tests with the negative target after
c:pisot-separation. For small `ε`, large `N` and every shape, at every scale where the
opposite-side rows are nonzero: the forms `cxfnbForms` are nonzero with entries at most
`2N^{10A_1}`, there are at most `(4H + 4H_- + 10) 9^d Q^{2dF_1}` of them, and
`CXFnwSlopeTests` holds for all velocities giving every form a value `Q^{−10dF_1}`-far from
`ℤ`. -/
theorem cxfnb_slope_reduction (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      CXFnwSepOppAtScale β ε N → ∀ sh : CSampLocalShape β,
        (∀ f ∈ cxfnbForms sh ε N, f ≠ 0 ∧ ∀ i, (‖f i‖ : ℝ) ≤ 2 * N ^ (10 * csampA1 β)) ∧
        ((cxfnbForms sh ε N).card : ℝ) ≤
          (4 * (csampH β ε N : ℝ) + 4 * (cnegHm β ε N : ℝ) + 10) * 9 ^ dimP β *
            csampQ β ε N ^ (2 * dimP β * csampF1 β) ∧
        ∀ V : Fin sh.ng → Fin (dimP β - 1) → ℝ,
          (∀ f ∈ cxfnbForms sh ε N,
            csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ distZ (csepFormVal f V)) →
          CXFnwSlopeTests β sh.g₀ ε N V := by
  obtain ⟨ε₀, hε₀, hsep⟩ := csep_separation hP hd (1 : Fld β) one_ne_zero
  obtain ⟨-, -, -, -, -, -, -, -, -, hA1n, -⟩ := csep_exponents hP hd
  have hF : 200 * dimP β ≤ csampF1 β := by
    have e : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    have : dimP β ≤ dimP β * dimP β := Nat.le_mul_of_pos_right _ (by omega)
    have hA1F := csep_A1_le_F1 (β := β)
    rw [e] at hA1n
    omega
  have hF2 : 2 ≤ csampF1 β := by omega
  have hη1 : csampEtaStar β ≤ 1 := by
    have := csep_d_etaStar_le hP hd
    have h0 := (csep_etaStar_pos hP hd).le
    have : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    nlinarith
  have hF0 : (0 : ℝ) ≤ csampF1 β := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  set e₁ : ℝ := min (min ε₀ (1 / ((csampF1 β : ℝ) + 7)))
    (min (min (1 / (10 * ((csampA1 β : ℝ) + 2))) (1 / 100)) (1 / (20 * ((csampF1 β : ℝ) + 1))))
    with he₁
  have he₁0 : 0 < e₁ := by
    refine lt_min (lt_min hε₀ (by positivity)) (lt_min (lt_min (by positivity) (by norm_num))
      (by positivity))
  refine ⟨e₁, he₁0, fun ε hε hεle => ?_⟩
  have hεε₀ : ε ≤ ε₀ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1 := by
    have := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2)) :=
    hεle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε1 : ε ≤ 1 / 100 :=
    hεle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεF1 : ε * ((csampF1 β : ℝ) + 1) ≤ 1 / 20 := by
    have := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨N₀, hN₀⟩ := hsep ε hε hεε₀
  obtain ⟨N₁, hN₁⟩ := cnegT_sep_part1 hP hd hε
  obtain ⟨N₂, hN₂⟩ := cxfnb_form_entry hP hd hε hεF hεA
  obtain ⟨N₃, hN₃⟩ := cxfnw_rows_ne_zero hP hd hε hεA
  obtain ⟨N₄, hN₄⟩ := cxfnb_same_holds hP hd hε hεA
  obtain ⟨N₅, hN₅⟩ := cxfnb_cent_holds hP hd hε hε1 hεA hεF1
  refine ⟨max (max (max N₀ N₁) (max N₂ N₃)) (max N₄ N₅), fun N hN hopp sh => ?_⟩
  have hsc := hN₀ N (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN)
  have h1 := hN₁ N (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN)
  have hent := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN) hsc sh
  have hrows := hN₃ N (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN)
  have hsame := hN₄ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hcent := hN₅ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  refine ⟨fun f hf => ⟨(Finset.mem_filter.1 hf).2, hent f (Finset.mem_filter.1 hf).1⟩, ?_,
    fun V hV => cxfnb_slopeTests_of_forms hP sh hsc h1 hrows hopp hsame hcent hF hF2 hη1 V hV⟩
  exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (cxfnb_card_cand hP sh ε N)

end GelfondSarnak.PisotNumeration
