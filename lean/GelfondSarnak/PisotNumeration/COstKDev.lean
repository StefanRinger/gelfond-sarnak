import GelfondSarnak.PisotNumeration.COstKCount

/-!
# Marked Ostrowski cube: large deviations of the bad centers

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "the number of centers at
which an external offset is bad is at most `n / (2r)` outside an event of probability
`O(Q^{-κ})`." Under Haar measure, block events at separated centers are almost independent
(`costk_cond_le`), so `|∩_{k ∈ S} Bad_k| ≤ (8(A+1)τ)^{#S}`; a union over subsets bounds the
probability of many bad centers. Under an offset law the same holds up to `Q^{-3}` per arc.

* `costk_dev_inter`, `costk_dev_many`: the Haar bounds;
* `costk_fract_iff`, `costk_arc_cells`: transfer of the arc bound to unions of cells;
* `costk_dev_law`: the bound under an offset law.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- Paper: c:ostrowski-cube. Bad block events at separated centers:
`|∩_{k ∈ S} Bad_k| ≤ (8(A+1)τ)^{#S}`. -/
theorem costk_dev_inter (hb : Bounded a A) (lo hi : ℕ → ℕ) (𝒰 : ℕ → Finset ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 1 ≤ lo k ∧ lo k ≤ hi k ∧ CostkClosed a (lo k) (hi k) (𝒰 k) ∧
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (hi k) x ∈ 𝒰 k} ≤ ENNReal.ofReal τ)
    (hsep : ∀ k ∈ S, ∀ k' ∈ S, k < k' → hi k ≤ lo k') :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k ∈ S, cellIndex a (hi k) x ∈ 𝒰 k} ≤
      ENNReal.ofReal ((8 * (A + 1) * τ) ^ S.card) := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [card_empty, pow_zero, ENNReal.ofReal_one]
    exact (measure_mono fun x (hx : x ∈ {x | _ ∧ _}) => hx.1).trans (by rw [Real.volume_Ico]; simp)
  | insert k S hlt ih =>
    have hkS : k ∉ S := fun h => lt_irrefl _ (hlt k h)
    have ih' := ih (fun k' h => hS k' (mem_insert_of_mem h))
      (fun k₁ h₁ k₂ h₂ => hsep k₁ (mem_insert_of_mem h₁) k₂ (mem_insert_of_mem h₂))
    obtain ⟨hlo, hlh, hcl, hτk⟩ := hS k (mem_insert_self k S)
    set ℰ := (range (q a (lo k))).filter fun u => ∀ k' ∈ S, prefixVal a (hi k') u ∈ 𝒰 k'
    have hpre : ∀ x, ∀ k' ∈ S, cellIndex a (hi k') x = prefixVal a (hi k') (cellIndex a (lo k) x) :=
      fun x k' hk' => costk_cellIndex_prefix' hb
        (hsep k' (mem_insert_of_mem hk') k (mem_insert_self k S) (hlt k' hk')) x
    have hE : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k' ∈ S, cellIndex a (hi k') x ∈ 𝒰 k'} =
        {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (lo k) x ∈ ℰ} := by
      ext x
      simp only [Set.mem_ofPred_eq, ℰ, mem_filter, mem_range]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨h0, (cost_cellIndex_spec hb _ x).1, fun k' hk' => hpre x k' hk' ▸ h1 k' hk'⟩
      · rintro ⟨h0, _, h1⟩
        exact ⟨h0, fun k' hk' => (hpre x k' hk').symm ▸ h1 k' hk'⟩
    have hset : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k' ∈ insert k S, cellIndex a (hi k') x ∈ 𝒰 k'} =
        {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (lo k) x ∈ ℰ ∧ cellIndex a (hi k) x ∈ 𝒰 k} := by
      ext x
      have := congrArg (x ∈ ·) hE
      simp only [Set.mem_ofPred_eq, eq_iff_iff] at this
      simp only [Set.mem_ofPred_eq, forall_mem_insert]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, (this.mp ⟨h0, h2⟩).2, h1⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2, (this.mpr ⟨h0, h1⟩).2⟩
    rw [hset]
    refine (costk_cond_le hb hlo hlh hcl ℰ (filter_subset _ _)).trans ?_
    rw [← hE]
    refine (mul_le_mul' (mul_le_mul' le_rfl ih') hτk).trans ?_
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      card_insert_of_notMem hkS, pow_succ]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

open Classical in
/-- Paper: c:ostrowski-cube. At least `L` bad centers: Haar probability at most
`2^{#T} (8(A+1)τ)^L`. -/
theorem costk_dev_many (hb : Bounded a A) (lo hi : ℕ → ℕ) (𝒰 : ℕ → Finset ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (T : Finset ℕ)
    (hT : ∀ k ∈ T, 1 ≤ lo k ∧ lo k ≤ hi k ∧ CostkClosed a (lo k) (hi k) (𝒰 k) ∧
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (hi k) x ∈ 𝒰 k} ≤ ENNReal.ofReal τ)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') (L : ℕ) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        L ≤ (T.filter fun k => cellIndex a (hi k) x ∈ 𝒰 k).card} ≤
      ENNReal.ofReal (2 ^ T.card * (8 * (A + 1) * τ) ^ L) := by
  have hsub : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        L ≤ (T.filter fun k => cellIndex a (hi k) x ∈ 𝒰 k).card} ⊆
      ⋃ S ∈ T.powersetCard L, {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k ∈ S, cellIndex a (hi k) x ∈ 𝒰 k} := by
    rintro x ⟨h0, hL⟩
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hL
    simp only [Set.mem_iUnion, mem_powersetCard, exists_prop, Set.mem_ofPred_eq]
    exact ⟨S, ⟨hS.trans (filter_subset _ _), hSc⟩, h0,
      fun k hk => (mem_filter.mp (hS hk)).2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  calc ∑ S ∈ T.powersetCard L,
        volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k ∈ S, cellIndex a (hi k) x ∈ 𝒰 k}
      ≤ ∑ S ∈ T.powersetCard L, ENNReal.ofReal ((8 * (A + 1) * τ) ^ L) := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hST, hSc⟩ := mem_powersetCard.mp hS
        rw [← hSc]
        exact costk_dev_inter hb lo hi 𝒰 hτ S (fun k hk => hT k (hST hk))
          (fun k hk k' hk' => hsep k (hST hk) k' (hST hk'))
    _ = ENNReal.ofReal ((T.powersetCard L).card * (8 * (A + 1) * τ) ^ L) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 ^ T.card * (8 * (A + 1) * τ) ^ L) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [card_powersetCard]
        exact_mod_cast Nat.choose_le_two_pow _ _

/-! ### Transfer to an offset law -/

lemma costk_fract_iff {t L R : ℝ} (hR : R - L ≤ 1) :
    (∃ n : ℤ, t - n ∈ Set.Ico L R) ↔ Int.fract (t - L) < R - L := by
  constructor
  · rintro ⟨n, h1, h2⟩
    have : Int.fract (t - L) = t - L - n := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨n, by ring⟩⟩
    rw [this]; linarith
  · intro h
    refine ⟨⌊t - L⌋, ?_, ?_⟩
    · have := Int.fract_nonneg (t - L); rw [Int.fract] at this; linarith
    · rw [Int.fract] at h; linarith

/-- The arc bound of an offset law, for a real observable `X`. -/
def CostkArc {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → ℝ) (C Q : ℝ) : Prop :=
  ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → ν {ω | Int.fract (X ω - b) < ℓ} ≤ ENNReal.ofReal (C * (ℓ + Q ^ (-3 : ℝ)))

/-- Paper: c:ostrowski-cube. An arc bound transfers to unions of level-`N` cells. -/
theorem costk_arc_cells (hb : Bounded a A) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hX : CostkArc ν X C Q) (N : ℕ)
    (𝒱 : Finset ℕ) (h𝒱 : 𝒱 ⊆ range (q a N)) :
    ν {ω | cellIndex a N (X ω) ∈ 𝒱} ≤ ENNReal.ofReal (C *
      ((volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱}).toReal + q a N * Q ^ (-3 : ℝ))) := by
  have hsub : {ω | cellIndex a N (X ω) ∈ 𝒱} ⊆ ⋃ u ∈ 𝒱, {ω | Int.fract (X ω - alpha a * u -
      Jleft a N (cflag a N u)) < Jlen a N (cflag a N u)} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨_, hω, ?_⟩
    obtain ⟨_, n, hn⟩ := cost_cellIndex_spec hb N (X ω)
    rw [← cost_Jlen_eq]
    have := (costk_fract_iff (t := X ω - alpha a * cellIndex a N (X ω))
      (cost_J_len hb N (cellIndex a N (X ω)))).mp ⟨n, hn⟩
    simpa [sub_sub] using this
  have hvol : (volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱}).toReal =
      ∑ u ∈ 𝒱, Jlen a N (cflag a N u) := by
    rw [costk_vol_cells_eq hb, filter_true_of_mem fun u hu => mem_range.mp (h𝒱 hu),
      ENNReal.toReal_sum fun u hu => ((measure_mono fun x (hx : x ∈ wordEvent a N u) =>
        hx.1).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne]
    refine sum_congr rfl fun u hu => ?_
    rw [cost_wordEvent_volume hb (mem_range.mp (h𝒱 hu)), ENNReal.toReal_ofReal
      (cost_Jlen_pos hb N (cost_cflag_le _ _)).le]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hQ3 : 0 ≤ Q ^ (-3 : ℝ) := Real.rpow_nonneg hQ _
  calc ∑ u ∈ 𝒱, ν {ω | Int.fract (X ω - alpha a * u - Jleft a N (cflag a N u)) <
        Jlen a N (cflag a N u)}
      ≤ ∑ u ∈ 𝒱, ENNReal.ofReal (C * (Jlen a N (cflag a N u) + Q ^ (-3 : ℝ))) := by
        refine sum_le_sum fun u _ => ?_
        have h := hX (alpha a * u + Jleft a N (cflag a N u)) (Jlen a N (cflag a N u))
          (cost_Jlen_pos hb N (cost_cflag_le _ _)).le
          (by rw [← cost_Jlen_eq]; exact cost_J_len hb N u)
        simpa [sub_sub] using h
    _ = ENNReal.ofReal (C * ((volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱}).toReal +
          𝒱.card * Q ^ (-3 : ℝ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg hC (add_nonneg
          (cost_Jlen_pos hb N (cost_cflag_le _ _)).le hQ3), hvol, ← mul_sum, sum_add_distrib,
          sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right ?_ hQ3)) hC)
        have := card_le_card h𝒱
        rw [card_range] at this
        exact_mod_cast this

open Classical in
/-- Paper: c:ostrowski-cube. Many bad centers under an offset law. -/
theorem costk_dev_law (hb : Bounded a A) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hX : CostkArc ν X C Q)
    (lo hi : ℕ → ℕ) (𝒰 : ℕ → Finset ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (T : Finset ℕ) (N : ℕ)
    (hT : ∀ k ∈ T, 1 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ N ∧ CostkClosed a (lo k) (hi k) (𝒰 k) ∧
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (hi k) x ∈ 𝒰 k} ≤ ENNReal.ofReal τ)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') (L : ℕ) :
    ν {ω | L ≤ (T.filter fun k => cellIndex a (hi k) (X ω) ∈ 𝒰 k).card} ≤
      ENNReal.ofReal (C * (2 ^ T.card * (8 * (A + 1) * τ) ^ L + q a N * Q ^ (-3 : ℝ))) := by
  set 𝒱 := (range (q a N)).filter fun u =>
    L ≤ (T.filter fun k => prefixVal a (hi k) u ∈ 𝒰 k).card
  have hpre : ∀ x, ∀ k ∈ T, cellIndex a (hi k) x = prefixVal a (hi k) (cellIndex a N x) :=
    fun x k hk => costk_cellIndex_prefix' hb (hT k hk).2.2.1 x
  have hcard : ∀ x, (T.filter fun k => cellIndex a (hi k) x ∈ 𝒰 k) =
      (T.filter fun k => prefixVal a (hi k) (cellIndex a N x) ∈ 𝒰 k) :=
    fun x => filter_congr fun k hk => by rw [hpre x k hk]
  have hmem : ∀ x, L ≤ (T.filter fun k => cellIndex a (hi k) x ∈ 𝒰 k).card ↔
      cellIndex a N x ∈ 𝒱 := fun x => by
    simp only [𝒱, mem_filter, mem_range, hcard x, (cost_cellIndex_spec hb N x).1, true_and]
  have h1 := costk_arc_cells hb hC hQ hX N 𝒱 (filter_subset _ _)
  have h2 := costk_dev_many hb lo hi 𝒰 hτ T (fun k hk => ⟨(hT k hk).1, (hT k hk).2.1,
    (hT k hk).2.2.2⟩) hsep L
  have e1 : {ω | L ≤ (T.filter fun k => cellIndex a (hi k) (X ω) ∈ 𝒰 k).card} =
      {ω | cellIndex a N (X ω) ∈ 𝒱} := by ext ω; exact hmem (X ω)
  have e2 : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ L ≤ (T.filter fun k => cellIndex a (hi k) x ∈ 𝒰 k).card} =
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒱} := by
    ext x; simp only [Set.mem_ofPred_eq, hmem x]
  rw [e1]
  rw [e2] at h2
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) hC))
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h2)

end GelfondSarnak.PisotNumeration.COst
