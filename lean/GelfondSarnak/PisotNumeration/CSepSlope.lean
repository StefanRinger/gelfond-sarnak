import GelfondSarnak.PisotNumeration.CSepMain

/-!
# The slope tests as finitely many nonzero integral forms (Paper, after `c:pisot-separation`)

"The slope tests for velocities `v_i ∈ 𝕋^{d−1}` are distance at least `Q^{−10dF_1}` from the
integers for the following integral forms: … For `i ≠ g` the two nonzero rows are in separate
groups, so there is no additional cancellation question. There are `O(Q^{2dF_1})` tests."

A form on the velocities `(v_i)_{i < ng}` is `f : Fin ng → ℤ^{d−1}`, evaluated as
`∑_i (f i)·v_i` (`csepFormVal`). `csepSlopeForms c sh ε N` is the finite set of all nonzero
forms of the five families of `CSampSlopeTests` with coefficient rows in the box of size
`⌊Q^{F_1}⌋`. Lemma `c:pisot-separation` shows that every tested form is nonzero, hence in this
set (`csep_slopeTests_of_forms`): the slope tests hold as soon as each of these finitely many
nonzero forms has value at distance at least `Q^{−10dF_1}` from `ℤ`. Each form has entries of
size at most `N^{10A_1}` and there are at most `4 ng (H+2) 9^d Q^{2dF_1}` of them
(`csep_slopeForms_props`). Main statement: `csep_slope_reduction`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

/-- The box `{k : |k_i| ≤ B}` of integral rows. -/
def csepBox (n : ℕ) (B : ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-B) B

theorem csep_mem_box_of_norm {n : ℕ} {k : Fin n → ℤ} {x : ℝ} (h : ‖k‖ ≤ x) :
    k ∈ csepBox n ⌊x⌋ := by
  rw [csepBox, Fintype.mem_piFinset]
  intro i
  have hi := (calg_abs_le_norm k i).trans h
  rw [abs_le] at hi
  rw [Finset.mem_Icc]
  constructor
  · have : -k i ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 hi.2

theorem csep_card_box (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((csepBox n ⌊x⌋).card : ℝ) ≤ (3 * x) ^ n := by
  rw [csepBox, Fintype.card_piFinset_const, Nat.cast_pow]
  have hB : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 (by linarith)
  have hc : ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℝ) = 2 * ⌊x⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊x⌋) (b := ⌊x⌋) (by omega)
    have h2 : ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℤ) = 2 * ⌊x⌋ + 1 := by rw [this]; ring
    exact_mod_cast h2
  rw [hc]
  have := Int.floor_le x
  gcongr
  linarith

/-- The value `∑_i (f i)·v_i` of a form on the velocities. -/
def csepFormVal {ng n : ℕ} (f : Fin ng → Fin n → ℤ) (V : Fin ng → Fin n → ℝ) : ℝ :=
  ∑ i, cupRow (f i) (V i)

theorem csep_cupRow_add {n : ℕ} (u u' : Fin n → ℤ) (v : Fin n → ℝ) :
    cupRow (u + u') v = cupRow u v + cupRow u' v := by
  unfold cupRow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.add_apply]
  push_cast
  ring

theorem csep_cupRow_zero {n : ℕ} (v : Fin n → ℝ) : cupRow (0 : Fin n → ℤ) v = 0 := by
  simp [cupRow]

theorem csep_formVal_single {ng n : ℕ} (i : Fin ng) (u : Fin n → ℤ) (V : Fin ng → Fin n → ℝ) :
    csepFormVal (Pi.single i u) V = cupRow u (V i) := by
  unfold csepFormVal
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, csep_cupRow_zero])
    (by simp), Pi.single_eq_same]

theorem csep_formVal_add {ng n : ℕ} (f f' : Fin ng → Fin n → ℤ) (V : Fin ng → Fin n → ℝ) :
    csepFormVal (f + f') V = csepFormVal f V + csepFormVal f' V := by
  unfold csepFormVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, csep_cupRow_add]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

section Forms

variable (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ)

variable (β) in
/-- The coefficient bound `⌊Q^{F_1}⌋`. -/
def csepBq : ℤ := ⌊csampQ β ε N ^ csampF1 β⌋

/-- The candidate forms of the five families of slope tests. -/
def csepSlopeCand : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ csepBox (dimP β - 1) (csepBq β ε N)).image
      fun p : Fin sh.ng × (Fin (dimP β - 1) → ℤ) =>
        (Pi.single p.1 (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • p.2) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((Finset.univ ×ˢ (Finset.range (csampH β ε N + 1) ×ˢ csepBox (dimP β) (csepBq β ε N))).image
      fun p : Fin sh.ng × (ℕ × (Fin (dimP β) → ℤ)) =>
        (Pi.single p.1 (p.2.2 ᵥ* calgW c (csampM0 β ε N)
          (p.2.1 * csampW β ε N + csampU0 β ε N)) : Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((csepBox (dimP β) (csepBq β ε N)).image fun k : Fin (dimP β) → ℤ =>
        (Pi.single sh.g₀ (k ᵥ* calgW c (csampM0 β ε N) (csampR β ε N)) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((csepBox (dimP β) (csepBq β ε N)).image fun k : Fin (dimP β) → ℤ =>
        (Pi.single sh.g₀ (k ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((Finset.univ ×ˢ (Finset.range (csampH β ε N + 1) ×ˢ
      (csepBox (dimP β) (csepBq β ε N) ×ˢ csepBox (dimP β) (csepBq β ε N)))).image
      fun p : Fin sh.ng × (ℕ × ((Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ))) =>
        (Pi.single p.1 (p.2.2.1 ᵥ* calgW c (csampM0 β ε N)
            (p.2.1 * csampW β ε N + csampU0 β ε N)) +
          Pi.single sh.g₀ (p.2.2.2 ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ)) ∪
  ((Finset.univ ×ˢ (csepBox (dimP β - 1) (csepBq β ε N) ×ˢ csepBox (dimP β) (csepBq β ε N))).image
      fun p : Fin sh.ng × ((Fin (dimP β - 1) → ℤ) × (Fin (dimP β) → ℤ)) =>
        (Pi.single p.1 (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • p.2.1) +
          Pi.single sh.g₀ (p.2.2 ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)) :
          Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- The nonzero slope-test forms. -/
def csepSlopeForms : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  (csepSlopeCand c sh ε N).filter (· ≠ 0)

end Forms

theorem csep_single_ne_zero {ng n : ℕ} (i : Fin ng) {u : Fin n → ℤ} (hu : u ≠ 0) :
    (Pi.single i u : Fin ng → Fin n → ℤ) ≠ 0 := by
  intro h
  apply hu
  have := congrFun h i
  rwa [Pi.single_eq_same] at this

theorem csep_pair_ne_zero {ng n : ℕ} {i g : Fin ng} (hig : i ≠ g) (u : Fin n → ℤ)
    {u' : Fin n → ℤ} (hu' : u' ≠ 0) :
    (Pi.single i u + Pi.single g u' : Fin ng → Fin n → ℤ) ≠ 0 := by
  intro h
  apply hu'
  have := congrFun h g
  rwa [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hig), Pi.single_eq_same, zero_add] at this

theorem csep_nsmul_ne_zero {n : ℕ} {m : ℤ} (hm : m ≠ 0) {k : Fin n → ℤ} (hk : k ≠ 0) :
    m • k ≠ 0 := by
  intro h
  apply hk
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hm

/-- Paper: the slope tests (after c:pisot-separation) follow from finitely many nonzero
forms: at a scale where `c:pisot-separation` holds, every slope-test form is one of
`csepSlopeForms`. -/
theorem csep_slopeTests_of_forms (hP : IsPisot β) (c : Fld β) (sh : CSampLocalShape β)
    {ε N : ℝ} (hsc : CSepAtScale β c ε N) (hF : 200 * dimP β ≤ csampF1 β) (hF2 : 2 ≤ csampF1 β)
    (hη1 : csampEtaStar β ≤ 1) (D : CSampLocalDatum sh)
    (hD : ∀ f ∈ csepSlopeForms c sh ε N,
      csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ distZ (csepFormVal f D.vel)) :
    CSampSlopeTests c sh ε N D := by
  obtain ⟨h1, h2, h3, hsz, -⟩ := hsc
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hQF : ∀ n : ℕ, n ≤ csampF1 β → Q ^ n ≤ Q ^ csampF1 β := fun n hn =>
    pow_le_pow_right₀ hQ1 hn
  have hηF : Q ^ csampEtaStar β ≤ Q ^ csampF1 β := by
    calc Q ^ csampEtaStar β ≤ Q ^ ((1 : ℕ) : ℝ) :=
          csep_rpow_mono hQ1 (by push_cast; exact hη1)
      _ = Q ^ 1 := Real.rpow_natCast Q 1
      _ ≤ Q ^ csampF1 β := hQF 1 (by omega)
  have hηd : Q ^ csampEtaStar β ≤ Q ^ (200 * dimP β) := by
    calc Q ^ csampEtaStar β ≤ Q ^ ((1 : ℕ) : ℝ) :=
          csep_rpow_mono hQ1 (by push_cast; exact hη1)
      _ = Q ^ 1 := Real.rpow_natCast Q 1
      _ ≤ Q ^ (200 * dimP β) := pow_le_pow_right₀ hQ1 (by have := calg_dimP_pos (β := β); omega)
  have hNne : ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (calgNβ_pos (by linarith [hP.2.1] : β ≠ 0)).ne')
  have hbox : ∀ {n : ℕ} {k : Fin n → ℤ}, (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      k ∈ csepBox n (csepBq β ε N) := fun h => csep_mem_box_of_norm h
  -- membership of a candidate in the forms
  have hmem : ∀ f, f ∈ csepSlopeCand c sh ε N → f ≠ 0 → f ∈ csepSlopeForms c sh ε N :=
    fun f hf h0 => Finset.mem_filter.2 ⟨hf, h0⟩
  have hdisc : ∀ {i : Fin sh.ng} {r : ℕ}, CSampDiscarded sh ε N i r →
      r ∈ Finset.range (csampH β ε N + 1) := fun h => Finset.mem_range.2 (by
        have := h.2.1; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k hk hkQ
    have := hD (Pi.single i (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k)) (hmem _ (by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ?_)))))
      exact ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hbox hkQ⟩, rfl⟩)
      (csep_single_ne_zero _ (csep_nsmul_ne_zero hNne hk)))
    rwa [csep_formVal_single] at this
  · intro i r hr k hk hkQ
    have hne := h1 _ (Or.inr (Or.inr ⟨r, hr.1, hr.2.1, rfl⟩)) k hk hkQ
    have := hD (Pi.single i (k ᵥ* calgW c (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N)))
      (hmem _ (by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ?_)))))
        exact ⟨(i, r, k), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨hdisc hr, hbox (hkQ.trans (hQF _ hF))⟩⟩, rfl⟩)
        (csep_single_ne_zero _ hne))
    rwa [csep_formVal_single] at this
  · intro k hk hkQ
    have hb := hbox (hkQ.trans (hQF _ hF))
    constructor
    · have hne := h1 _ (Or.inl rfl) k hk hkQ
      have := hD (Pi.single sh.g₀ (k ᵥ* calgW c (csampM0 β ε N) (csampR β ε N))) (hmem _ (by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ?_))))
          exact ⟨k, hb, rfl⟩) (csep_single_ne_zero _ hne))
      rwa [csep_formVal_single] at this
    · have hne := h1 _ (Or.inr (Or.inl rfl)) k hk hkQ
      have := hD (Pi.single sh.g₀ (k ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)))
        (hmem _ (by
          refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ?_)))
          exact ⟨k, hb, rfl⟩) (csep_single_ne_zero _ hne))
      rwa [csep_formVal_single] at this
  · intro i r hr k hk ℓ hℓ hℓQ
    have hkQ := hsz k hk
    set u := k ᵥ* calgW c (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N)
    set u' := ℓ ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)
    have hu'0 : u' ≠ 0 := h1 _ (Or.inr (Or.inl rfl)) ℓ hℓ (hℓQ.trans hηd)
    have hne : (Pi.single i u + Pi.single sh.g₀ u' : Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        refine csep_single_ne_zero _ (h2 r hr.1 hr.2.1 (fun h => hr.2.2 ⟨rfl, h⟩) k hk ℓ hℓ hℓQ)
      · exact csep_pair_ne_zero hig u hu'0
    have := hD _ (hmem _ (by
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ?_))
        exact ⟨(i, r, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨hdisc hr, Finset.mem_product.2
            ⟨hbox (hkQ.trans (hQF 2 hF2)), hbox (hℓQ.trans hηF)⟩⟩⟩, rfl⟩) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this
  · intro i k hk hkQ ℓ hℓ hℓQ
    set nc : ℤ := (calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)
    set u' := ℓ ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N)
    have hne : (Pi.single i (nc • k) + Pi.single sh.g₀ u' :
        Fin sh.ng → Fin (dimP β - 1) → ℤ) ≠ 0 := by
      by_cases hig : i = sh.g₀
      · subst hig
        rw [← Pi.single_add]
        exact csep_single_ne_zero _ (h3 k hkQ ℓ hℓ hℓQ)
      · rw [add_comm]
        exact csep_pair_ne_zero (Ne.symm hig) u' (csep_nsmul_ne_zero hNne hk)
    have := hD _ (hmem _ (by
        refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
        exact ⟨(i, k, ℓ), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨hbox hkQ, hbox (hℓQ.trans hηF)⟩⟩, rfl⟩) hne)
    rwa [csep_formVal_add, csep_formVal_single, csep_formVal_single] at this

theorem csep_norm_le_of_mem_box {n : ℕ} {k : Fin n → ℤ} {x : ℝ} (hx : 0 ≤ x)
    (h : k ∈ csepBox n ⌊x⌋) : ‖k‖ ≤ x := by
  refine (pi_norm_le_iff_of_nonneg hx).2 fun i => ?_
  rw [csepBox, Fintype.mem_piFinset] at h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (h i)
  rw [Int.norm_eq_abs, abs_le]
  have h3 := Int.floor_le x
  constructor
  · have : ((-⌊x⌋ : ℤ) : ℝ) ≤ k i := by exact_mod_cast h1
    push_cast at this
    linarith
  · have : (k i : ℝ) ≤ ⌊x⌋ := by exact_mod_cast h2
    linarith

section Props

variable (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ)

/-- The rows `N_β^{M₀−b₀}k' + k w_b + ℓ w_{b'}` with `b, b' ≤ M₀` and coefficient rows of size
at most `Q^{F_1}`. -/
def CSepIsRow (v : Fin (dimP β - 1) → ℤ) : Prop :=
  ∃ (k' : Fin (dimP β - 1) → ℤ) (k ℓ : Fin (dimP β) → ℤ) (b b' : ℕ),
    b ≤ csampM0 β ε N ∧ b' ≤ csampM0 β ε N ∧
    (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β ∧ (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β ∧
    (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β ∧
    v = ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
      k ᵥ* calgW c (csampM0 β ε N) b + ℓ ᵥ* calgW c (csampM0 β ε N) b'

theorem csep_isRow_general {k' : Fin (dimP β - 1) → ℤ} {k ℓ : Fin (dimP β) → ℤ} {b b' : ℕ}
    (hb : b ≤ csampM0 β ε N) (hb' : b' ≤ csampM0 β ε N)
    (hk' : (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β) (hk : (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β)
    (hℓ : (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β) :
    CSepIsRow c ε N (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
      k ᵥ* calgW c (csampM0 β ε N) b + ℓ ᵥ* calgW c (csampM0 β ε N) b') :=
  ⟨k', k, ℓ, b, b', hb, hb', hk', hk, hℓ, rfl⟩

theorem csep_QF_nonneg (hP : IsPisot β) : (0 : ℝ) ≤ csampQ β ε N ^ csampF1 β := by
  have : (0 : ℝ) ≤ β := by linarith [hP.2.1]
  unfold csampQ; positivity

theorem csep_isRow_zero (hP : IsPisot β) : CSepIsRow c ε N 0 := by
  have h0 := csep_QF_nonneg ε N hP
  refine ⟨0, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, by simpa using h0, by simpa using h0,
    by simpa using h0, ?_⟩
  simp [zero_vecMul]

/-- Every entry of a candidate form is a row. -/
theorem csep_cand_rows (hP : IsPisot β) (hRM : csampR β ε N ≤ csampM0 β ε N)
    (hRsM : csampRstar β ε N ≤ csampM0 β ε N)
    (hbM : ∀ r : ℕ, r ≤ csampH β ε N → r * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N)
    {f : Fin sh.ng → Fin (dimP β - 1) → ℤ} (hf : f ∈ csepSlopeCand c sh ε N) (j : Fin sh.ng) :
    CSepIsRow c ε N (f j) := by
  have h0 := csep_QF_nonneg ε N hP
  have hz : (‖(0 : Fin (dimP β) → ℤ)‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β := by simpa using h0
  have hz' : (‖(0 : Fin (dimP β - 1) → ℤ)‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β := by simpa using h0
  have hbx : ∀ {n : ℕ} {k : Fin n → ℤ}, k ∈ csepBox n (csepBq β ε N) →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β := fun h => csep_norm_le_of_mem_box h0 h
  have hZ := csep_isRow_zero c ε N hP
  have hM0 := Nat.zero_le (csampM0 β ε N)
  simp only [csepSlopeCand, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_range] at hf
  rcases hf with (((((⟨⟨i, k'⟩, hk', rfl⟩ | ⟨⟨i, r, k⟩, ⟨hr, hk⟩, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨⟨i, r, k, ℓ⟩, ⟨hr, hk, hℓ⟩, rfl⟩) | ⟨⟨i, k', ℓ⟩, ⟨hk', hℓ⟩, rfl⟩)
  · rw [Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N hM0 hM0 (hbx hk') hz hz
      simpa [zero_vecMul] using this
    · exact hZ
  · rw [Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N (hbM r (by dsimp only at hr; omega)) hM0 hz' (hbx hk) hz
      simpa [zero_vecMul] using this
    · exact hZ
  · rw [Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N hRM hM0 hz' (hbx hk) hz
      simpa [zero_vecMul] using this
    · exact hZ
  · rw [Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N hRsM hM0 hz' (hbx hk) hz
      simpa [zero_vecMul] using this
    · exact hZ
  · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N (hbM r (by dsimp only at hr; omega)) hRsM hz' (hbx hk) (hbx hℓ)
      simpa using this
    · have := csep_isRow_general c ε N (hbM r (by dsimp only at hr; omega)) hM0 hz' (hbx hk) hz
      simpa [zero_vecMul] using this
    · have := csep_isRow_general c ε N hM0 hRsM hz' hz (hbx hℓ)
      simpa [zero_vecMul] using this
    · simpa using hZ
  · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]; split_ifs
    · have := csep_isRow_general c ε N hM0 hRsM (hbx hk') hz (hbx hℓ)
      simpa [zero_vecMul] using this
    · have := csep_isRow_general c ε N hM0 hM0 (hbx hk') hz hz
      simpa [zero_vecMul] using this
    · have := csep_isRow_general c ε N hM0 hRsM hz' hz (hbx hℓ)
      simpa [zero_vecMul] using this
    · simpa using hZ

/-- The number of candidate forms is at most `4 ng (H+2) 9^d Q^{2dF_1}`. -/
theorem csep_card_cand (hP : IsPisot β) :
    ((csepSlopeCand c sh ε N).card : ℝ) ≤
      4 * sh.ng * (csampH β ε N + 2) * 9 ^ dimP β * csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
  have hQ1 : 1 ≤ csampQ β ε N := one_le_pow₀ hP.2.1.le
  set x := csampQ β ε N ^ csampF1 β with hx
  have hx1 : 1 ≤ x := one_le_pow₀ hQ1
  set Y := 3 * x with hY
  have hY1 : 1 ≤ Y := by linarith
  set X := ((csepBox (dimP β) (csepBq β ε N)).card : ℝ) with hX
  set X' := ((csepBox (dimP β - 1) (csepBq β ε N)).card : ℝ) with hX'
  have hXb : X ≤ Y ^ dimP β := csep_card_box _ hx1
  have hX'b : X' ≤ Y ^ (dimP β - 1) := csep_card_box _ hx1
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hX'0 : 0 ≤ X' := Nat.cast_nonneg _
  have hY2 : ∀ n : ℕ, n ≤ 2 * dimP β → Y ^ n ≤ Y ^ (2 * dimP β) := fun n hn =>
    pow_le_pow_right₀ hY1 hn
  have hXY : X ≤ Y ^ (2 * dimP β) := hXb.trans (hY2 _ (by omega))
  have hX'Y : X' ≤ Y ^ (2 * dimP β) := hX'b.trans (hY2 _ (by omega))
  have hXX : X * X ≤ Y ^ (2 * dimP β) := by
    calc X * X ≤ Y ^ dimP β * Y ^ dimP β := mul_le_mul hXb hXb hX0 (by positivity)
      _ = Y ^ (2 * dimP β) := by rw [← pow_add]; ring_nf
  have hX'X : X' * X ≤ Y ^ (2 * dimP β) := by
    calc X' * X ≤ Y ^ (dimP β - 1) * Y ^ dimP β := mul_le_mul hX'b hXb hX0 (by positivity)
      _ = Y ^ (dimP β - 1 + dimP β) := by rw [← pow_add]
      _ ≤ Y ^ (2 * dimP β) := hY2 _ (by omega)
  have hng : (1 : ℝ) ≤ sh.ng := by
    rcases sh.ng_mem with h | h <;> rw [h] <;> norm_num
  set H : ℝ := (csampH β ε N : ℝ)
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hcard : ((csepSlopeCand c sh ε N).card : ℝ) ≤
      sh.ng * X' + sh.ng * (H + 1) * X + X + X + sh.ng * ((H + 1) * (X * X)) +
        sh.ng * (X' * X) := by
    unfold csepSlopeCand
    refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
    push_cast
    refine add_le_add ?_ ?_
    · refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
      push_cast
      refine add_le_add ?_ ?_
      · refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
        push_cast
        refine add_le_add ?_ (Nat.cast_le.2 Finset.card_image_le)
        refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
        push_cast
        refine add_le_add ?_ (Nat.cast_le.2 Finset.card_image_le)
        refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
        push_cast
        refine add_le_add ?_ ?_
        · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
        · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            Finset.card_range]
          push_cast; ring_nf; rfl
      · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, Finset.card_range]
        push_cast; ring_nf; rfl
    · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      push_cast; ring_nf; rfl
  refine hcard.trans ?_
  have hYp : Y ^ (2 * dimP β) = 9 ^ dimP β * csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
    rw [hY, mul_pow, hx, ← pow_mul, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
    ring_nf
  have hR : 4 * (sh.ng : ℝ) * (H + 2) * 9 ^ dimP β * csampQ β ε N ^ (2 * dimP β * csampF1 β) =
      4 * sh.ng * (H + 2) * Y ^ (2 * dimP β) := by rw [hYp]; ring
  rw [hR]
  have hY0 : 0 ≤ Y ^ (2 * dimP β) := by positivity
  have e1 : sh.ng * X' ≤ sh.ng * Y ^ (2 * dimP β) := mul_le_mul_of_nonneg_left hX'Y (by linarith)
  have e2 : sh.ng * (H + 1) * X ≤ sh.ng * (H + 1) * Y ^ (2 * dimP β) :=
    mul_le_mul_of_nonneg_left hXY (by positivity)
  have e3 : sh.ng * ((H + 1) * (X * X)) ≤ sh.ng * ((H + 1) * Y ^ (2 * dimP β)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXX (by positivity)) (by positivity)
  have e4 : sh.ng * (X' * X) ≤ sh.ng * Y ^ (2 * dimP β) :=
    mul_le_mul_of_nonneg_left hX'X (by positivity)
  have e5 : 2 * Y ^ (2 * dimP β) ≤ 2 * sh.ng * Y ^ (2 * dimP β) := by nlinarith
  nlinarith

end Props

theorem csep_A1_le_F1 : csampA1 β ≤ csampF1 β := by
  unfold csampF1 csampB1
  have h : 1 ≤ 10 ^ 4 * (dimP β + 1) * (100 * (dimP β + 1)) :=
    Nat.succ_le_of_lt (by positivity)
  calc csampA1 β = 1 * csampA1 β := (one_mul _).symm
    _ ≤ 10 ^ 4 * (dimP β + 1) * (100 * (dimP β + 1)) * csampA1 β := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- Paper: the slope tests after c:pisot-separation, case (P). For sufficiently small fixed
`ε` and large `N`, and every shape of the local theorem: the finite set `csepSlopeForms` of
integral forms in the velocities consists of nonzero forms with entries of size at most
`N^{10A_1}`; it has at most `4 ng (H+2) 9^d Q^{2dF_1}` elements; and the slope tests
`CSampSlopeTests` hold for every datum whose velocities give every one of these forms a
value at distance at least `Q^{−10dF_1}` from `ℤ`. -/
theorem csep_slope_reduction (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) (hc : c ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ sh : CSampLocalShape β,
        (∀ f ∈ csepSlopeForms c sh ε N, f ≠ 0 ∧
          ∀ i, (‖f i‖ : ℝ) ≤ N ^ (10 * csampA1 β)) ∧
        ((csepSlopeForms c sh ε N).card : ℝ) ≤
          4 * sh.ng * (csampH β ε N + 2) * 9 ^ dimP β *
            csampQ β ε N ^ (2 * dimP β * csampF1 β) ∧
        ∀ D : CSampLocalDatum sh,
          (∀ f ∈ csepSlopeForms c sh ε N,
            csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
              distZ (csepFormVal f D.vel)) →
          CSampSlopeTests c sh ε N D := by
  obtain ⟨ε₀, hε₀, hsep⟩ := csep_separation hP hd c hc
  obtain ⟨-, -, -, -, -, -, -, -, -, hA1n, -⟩ := csep_exponents hP hd
  have hdd : 4 ≤ dimP β * dimP β := Nat.mul_le_mul hd hd
  have hA1F := csep_A1_le_F1 (β := β)
  have hF : 200 * dimP β ≤ csampF1 β := by
    have e : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    have : dimP β ≤ dimP β * dimP β := Nat.le_mul_of_pos_right _ (by omega)
    rw [e] at hA1n
    omega
  have hF2 : 2 ≤ csampF1 β := by omega
  have hη1 : csampEtaStar β ≤ 1 := by
    have := csep_d_etaStar_le hP hd
    have h0 := (csep_etaStar_pos hP hd).le
    have : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    nlinarith
  refine ⟨min ε₀ (1 / 5), lt_min hε₀ (by norm_num), fun ε hε hεle => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hsep ε hε (hεle.trans (min_le_left _ _))
  obtain ⟨N₁, hN₁⟩ := csep_scale hP hε (le_refl 1) (by
    have := hεle.trans (min_le_right _ _); push_cast; linarith) 0
  refine ⟨max N₀ N₁, fun N hN sh => ?_⟩
  have hsc := hN₀ N (le_trans (le_max_left _ _) hN)
  obtain ⟨-, -, -, hKH, -, -, -⟩ := hN₁ N (le_trans (le_max_right _ _) hN)
  have hRM : csampR β ε N ≤ csampM0 β ε N := by unfold csampR csampM0; nlinarith
  have hRsM : csampRstar β ε N ≤ csampM0 β ε N := by
    unfold csampRstar csampM0
    have : csampW β ε N / 2 ≤ 2 * csampW β ε N := by omega
    nlinarith
  have hbM : ∀ r : ℕ, r ≤ csampH β ε N →
      r * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N := fun r hr => by
    unfold csampU0 csampM0
    have := Nat.mul_le_mul_right (csampW β ε N) hr
    have : csampW β ε N / 10 ≤ 2 * csampW β ε N := by omega
    nlinarith
  refine ⟨fun f hf => ⟨(Finset.mem_filter.1 hf).2, fun i => ?_⟩, ?_,
    fun D hD => csep_slopeTests_of_forms hP c sh hsc hF hF2 hη1 D hD⟩
  · obtain ⟨k', k, ℓ, b, b', hb, hb', hk', hk, hℓ, he⟩ :=
      csep_cand_rows c sh ε N hP hRM hRsM hbM (Finset.mem_filter.1 hf).1 i
    rw [he]
    exact hsc.2.2.2.2 b b' hb hb' k' k ℓ hk' hk hℓ
  · exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (csep_card_cand c sh ε N hP)

end GelfondSarnak.PisotNumeration
