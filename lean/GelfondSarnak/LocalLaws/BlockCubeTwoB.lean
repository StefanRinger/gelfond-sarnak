import GelfondSarnak.LocalLaws.BlockCubeTwo

/-!
# Block cube: the bound of order two for one defect (application of block averaging)

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`, with Lemma
`cllt:fibonacci-block-averaging` (`fibBlockAveragingBound_holds`) applied to the integrand
`G = bcG` of order two, the block classes `bcCls`, the forced words `bcForce` and the good words
`bcGood`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

lemma bc_two_arith {c c' K₀ β γ : ℝ} {N W k₀ B : ℕ} (hc : 0 < c) (hc' : 0 < c')
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4) (hγ : β ≤ γ) (hN : W ≤ N * (2 * B + 1) + k₀ + B) :
    K₀ * (Real.exp (-(c * N)) + Real.exp (-(c' * γ * N))) ≤
      2 * |K₀| * Real.exp (min (4 * c) c' * (k₀ + B)) *
        Real.exp (-(min (4 * c) c' / (2 * B + 1) * β * W)) := by
  set l := min (4 * c) c'
  have hl0 : 0 < l := lt_min (by linarith) hc'
  have hl1 : l ≤ 4 * c := min_le_left _ _
  have hl2 : l ≤ c' := min_le_right _ _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : Real.exp (-(c * N)) ≤ Real.exp (-(l * β * N)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : l * β ≤ c := by nlinarith
    nlinarith
  have e2 : Real.exp (-(c' * γ * N)) ≤ Real.exp (-(l * β * N)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : l * β ≤ c' * γ := by nlinarith
    nlinarith
  have hNr : (W : ℝ) ≤ N * (2 * B + 1) + k₀ + B := by exact_mod_cast hN
  have hB1 : (0 : ℝ) < 2 * B + 1 := by positivity
  have e3 : -(l * β * N) ≤ l * (k₀ + B) + -(l / (2 * B + 1) * β * W) := by
    have h1 : l / (2 * B + 1) * β * W ≤ l * β * N + l / (2 * B + 1) * β * (k₀ + B) := by
      have : (W : ℝ) / (2 * B + 1) ≤ N + (k₀ + B) / (2 * B + 1) := by
        rw [div_le_iff₀ hB1, add_mul, div_mul_cancel₀ _ hB1.ne']; linarith
      calc l / (2 * B + 1) * β * W = l * β * (W / (2 * B + 1)) := by ring
        _ ≤ l * β * (N + (k₀ + B) / (2 * B + 1)) := by gcongr
        _ = _ := by ring
    have h2 : l / (2 * B + 1) * β * (k₀ + B) ≤ l * (k₀ + B) := by
      have hk : (0 : ℝ) ≤ k₀ + B := by positivity
      have : l / (2 * B + 1) * β ≤ l := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hB1]; nlinarith
      nlinarith
    linarith
  have hE : Real.exp (-(l * β * N)) ≤
      Real.exp (l * (k₀ + B)) * Real.exp (-(l / (2 * B + 1) * β * W)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr e3
  calc K₀ * (Real.exp (-(c * N)) + Real.exp (-(c' * γ * N)))
      ≤ |K₀| * (Real.exp (-(c * N)) + Real.exp (-(c' * γ * N))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |K₀| * (2 * Real.exp (-(l * β * N))) := by gcongr; linarith
    _ ≤ |K₀| * (2 * (Real.exp (l * (k₀ + B)) * Real.exp (-(l / (2 * B + 1) * β * W)))) := by
        gcongr
    _ = _ := by ring

variable {R : ℕ}

/-- Paper: cllt:blockcube. The bound of order two for one defect: block averaging at the
centres `bcK` with the classes of the defect patterns. -/
theorem bc_two {m : ℕ} (F : (Fin m → ℕ) → ℤ) (R e : ℕ) (p : BcPar) (B : ℕ)
    (hok : ∀ κ, p.E₁ + 1 ≤ κ → BcOK m p κ) (hB1 : p.E₁ + p.U + 2 * e + 10 ≤ B)
    (hU' : 2 * e + 2 ≤ p.U') (hL : p.U + 2 * e + 1 ≤ p.L)
    (he : (68 : ℝ) / 2 ^ e ≤ 1 / (10 ^ 4 * ((R + 1 : ℕ) : ℝ))) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ M C₁ : ℝ, ∃ C : ℝ, ∀ (W : ℕ) (θ : Fin (R + 1) → ℝ)
      (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ), (∀ s v v', ‖bb s v v'‖ ≤ 1) →
      ∀ (Θ : Type) [MeasurableSpace Θ] (η : Measure Θ) [IsFiniteMeasure η],
        η Set.univ ≤ ENNReal.ofReal M →
      ∀ off : Θ → Fin (R + 1) → ℝ, Measurable off →
        (∀ j : Fin (R + 1), j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
          η {ϑ | Int.fract (off ϑ j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹))) →
        ∫ ϑ, ‖∫ u in fibCube 3, bcG m F W θ bb (bcZ (off ϑ)) u‖ ∂η ≤
          C * Real.exp (-(lam * distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2 * W)) := by
  obtain ⟨c, c', hc, hc', hK₀⟩ := fibBlockAveragingBound_holds 2 (R + 1) B (by omega)
  refine ⟨min (4 * c) c' / (2 * B + 1), div_pos (lt_min (by linarith) hc') (by positivity),
    fun M C₁ => ?_⟩
  obtain ⟨K₀, hK⟩ := hK₀ M C₁
  set k₀ := B + p.E₁ + m + 2 with hk₀
  refine ⟨2 * |K₀| * Real.exp (min (4 * c) c' * (k₀ + B)),
    fun W θ bb hbb Θ _ η _ hηM off hoff harc => ?_⟩
  have hU := (hok _ le_rfl).hU
  have hUm := (hok _ le_rfl).hUm
  have hE := (hok _ le_rfl).hE
  have hEE := (hok _ le_rfl).hEE
  have hLE := (hok _ le_rfl).hL
  set K := bcK B k₀ W with hKdef
  have hKmem : ∀ k ∈ K, k₀ ≤ k ∧ k + B ≤ W := fun k hk => bc_K_mem hk
  have hKok : ∀ k ∈ K, BcOK m p (k - 1) := fun k hk =>
    hok _ (by have := (hKmem k hk).1; omega)
  have hcent : BcCentres m W p K :=
    ⟨hKok, fun k hk => by have := (hKmem k hk).1; omega,
      fun k hk => by have := (hKmem k hk).2; omega,
      fun k hk k' hk' hne => by rcases bc_K_sep hk hk' hne with h | h <;> omega⟩
  -- the data for block averaging
  set G : Θ → (Fin 3 → ℝ) → ℂ := fun ϑ u => bcG m F W θ bb (bcZ (off ϑ)) u with hG
  set cls : ℕ → Θ → (Fin 3 → ℝ) → Finset (Fin 3 → ℤ) :=
    fun k ϑ => bcCls p (k - 1) (bcZ (off ϑ)) with hcls
  set blk : ℕ → Θ → (Fin 3 → ℝ) → (Fin 3 → ℤ) → ℂ :=
    fun _ ϑ u a => bcBlk m F W θ (bcZ (off ϑ)) u a with hblk
  set β := distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2 with hβ
  set γ := 1 - Real.exp (-2 * β) with hγ
  have hGm : Measurable (Function.uncurry G) :=
    bc_G_measurable_comp m F W θ bb (bc_Z_measurable.comp (hoff.comp measurable_fst))
      measurable_snd
  have hG1 : ∀ ϑ x, ‖G ϑ x‖ ≤ 1 := fun ϑ x => bc_G_norm m F W θ bb hbb _ x
  have hGper : ∀ ϑ x (n : Fin (2 + 1) → ℤ), G ϑ (x + fibCastZ n) = G ϑ x := fun ϑ x n =>
    bc_G_add_int m F W θ bb _ x n
  have hcl : ∀ ϑ, FibClasses (2 + 1) K (fun k => cls k ϑ) := fun ϑ =>
    bc_classes K hKok (fun k hk k' hk' hne => by
      rcases bc_K_sep hk hk' hne with h | h <;> omega) (bcZ (off ϑ))
  have hblk1 : ∀ k ϑ x a, ‖blk k ϑ x a‖ ≤ 1 := fun k ϑ x a => (bc_blk_norm m F W θ _ x a).le
  have hfact : ∀ ϑ x (a : ∀ k ∈ K, Fin (2 + 1) → ℤ), (∀ k (hk : k ∈ K), a k hk ∈ cls k ϑ x) →
      G ϑ (fibShift x (∑ k ∈ K.attach, a k.1 k.2)) =
        G ϑ x * ∏ k ∈ K.attach, blk k.1 ϑ x (a k.1 k.2) := by
    intro ϑ x a ha
    classical
    set A : ℕ → Fin 3 → ℤ := fun k => if h : k ∈ K then a k h else 0 with hA
    have hAk : ∀ k (hk : k ∈ K), A k = a k hk := fun k hk => by simp only [hA, dif_pos hk]
    have hsum : ∑ k ∈ K.attach, a k.1 k.2 = ∑ k ∈ K, A k := by
      rw [← sum_attach K A]; exact sum_congr rfl fun k _ => (hAk k.1 k.2).symm
    have hprod : ∏ k ∈ K.attach, blk k.1 ϑ x (a k.1 k.2) =
        ∏ k ∈ K, bcBlk m F W θ (bcZ (off ϑ)) x (A k) := by
      rw [← prod_attach K (fun k => bcBlk m F W θ (bcZ (off ϑ)) x (A k))]
      exact prod_congr rfl fun k _ => by simp only [hblk, hAk k.1 k.2]
    rw [hsum, hprod]
    exact bc_G_fact F hcent θ bb A fun k hk => by rw [hAk k hk]; exact ha k hk
  have hbad : ∀ k ∈ K, ∀ j : Fin (R + 1), j.val ≠ 0 →
      volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
        fibCircWordOn (k - B) (k + B) y ∉ (fun k (_ : Fin (R + 1)) => bcGood p (k - 1) B) k j} ≤
        ENNReal.ofReal (1 / (10 ^ 4 * ((R + 1 : ℕ) : ℝ))) := by
    intro k hk j _
    have hk1 := (hKmem k hk).1
    have := bc_bad_vol (p := p) (κ := k - 1) (B := B) (e := e) hU' hU hL (by omega) (by omega)
      (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    exact this.trans (ENNReal.ofReal_le_ofReal he)
  have hforce : ∀ k ∈ K, ∀ i, FibLegalOn (bcForce p B k i) (k - B) (k + B) := fun k hk i =>
    bc_force_legal (hKok k hk) (by omega) (by have := (hKmem k hk).1; omega) i
  have havg : ∀ k ∈ K, ∀ ϑ, (∀ j : Fin (R + 1), j.val ≠ 0 →
      fibCircWordOn (k - B) (k + B) (off ϑ j) ∈
        (fun k (_ : Fin (R + 1)) => bcGood p (k - 1) B) k j) →
      ∀ x : Fin (2 + 1) → ℝ, (∀ i, fibCircWordOn (k - B) (k + B) (x i) = bcForce p B k i) →
        ‖((cls k ϑ x).card : ℂ)⁻¹ * ∑ a ∈ cls k ϑ x, blk k ϑ x a‖ ≤ 1 - γ := by
    intro k hk ϑ hgood x hx
    have hk1 := (hKmem k hk).1
    have hk2 := (hKmem k hk).2
    have e1 : k - 1 + 1 = k := by omega
    have hF : bcFw p (k - 1) (bcD (bcZ (off ϑ)) x) := by
      refine bc_force_fw (hKok k hk) (B := B) (by omega) (by omega) (bc_Z_zero _)
        (bc_force_blk2 (by omega) (hx 2)) (bc_force_blk0 (by omega) (by omega) (hx 0))
        fun s hs => ?_
      have hs' : s.val ≠ 0 := fun h => hs (Fin.ext h)
      have hg := hgood s hs'
      simp only at hg
      rw [← e1] at hg
      rw [bc_Z_ne _ hs]
      exact bc_good_reg hg
    have := bc_avg F (W := W) (hKok k hk) (by omega) θ hF
    simp only [hcls, hblk]
    rw [hγ, sub_sub_cancel]
    exact this
  have main := hK W K (fun k hk => ⟨by have := (hKmem k hk).1; omega, (hKmem k hk).2⟩)
    (fun k hk k' hk' hlt => by
      rcases bc_K_sep hk hk' (Nat.ne_of_lt hlt) with h | h <;> omega)
    Θ η hηM off hoff harc G hGm hG1 hGper cls hcl G blk hG1 hblk1 hfact
    (fun k _ => bcGood p (k - 1) B) (bcForce p B) γ hbad hforce havg
  have hβ0 : 0 ≤ β := sq_nonneg _
  have hβ1 : β ≤ 1 / 4 := by
    have := COst.costk_distZ_le_half (θ 0 * (bcDef m F p : ℝ))
    have h0 := COst.costk_distZ_nonneg (θ 0 * (bcDef m F p : ℝ))
    simp only [hβ]; nlinarith
  have hγβ : β ≤ γ := COst.costk_one_sub_exp hβ0 hβ1
  refine main.trans ((bc_two_arith hc hc' hβ0 hβ1 hγβ (bc_K_card B k₀ W)).trans (le_of_eq ?_))
  rw [mul_assoc (2 * |K₀|)]

end GelfondSarnak.LocalLaws
