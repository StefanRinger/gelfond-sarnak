import GelfondSarnak.LocalLaws.BlockCubeRed

/-!
# Block cube: the main theorem

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:blockcube`. The defects of `bc_defect` generate `ℤ`
(`BlockSpan`), so finitely many defects `d₁, …, d_n` with `gcd = 1` are used; the bound of order one
holds for each with the frequency `θ₀ d_i`, and `‖θ₀‖ ≤ K max_i ‖θ₀ d_i‖` (`COst.costk_distZ_gcd`).
The cube of order `J' + 1` reduces to order one with `r 2^{J'}` streams (`bc_cubeA_eq`).

Deviation from the paper: instead of a contact point and a progression of defects,
the defects are produced by the discrete intermediate value argument of `bc_defect`, one for each
non-unit divisor; at order two the first difference `d` of the isolated score suffices.

* `bc_bezout`: finitely many defects with `gcd = 1`;
* `bc_one_any`: the bound of order one with the frequency `θ₀`;
* `blockCube_holds : BlockCubeStatement` is assembled in `BlockCubeFinal`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

local notation "λI" => COst.costkLam

/-! ### Finitely many defects with `gcd = 1` -/

/-- Paper: cllt:blockcube. If every non-unit has a non-multiple with the property `P`, then
finitely many integers with `P` have `gcd = 1`. -/
lemma bc_bezout (P : ℤ → Prop) (hP : ∀ D : ℤ, ¬ IsUnit D → ∃ d, ¬ D ∣ d ∧ P d) :
    ∃ S : Finset ℤ, (∀ d ∈ S, P d) ∧ (S.image Int.natAbs).gcd id = 1 := by
  classical
  have key : ∀ n : ℕ, ∀ S : Finset ℤ, (∀ d ∈ S, P d) → (S.image Int.natAbs).gcd id = n →
      n ≠ 0 → ∃ S' : Finset ℤ, (∀ d ∈ S', P d) ∧ (S'.image Int.natAbs).gcd id = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hg hn
      by_cases h1 : n = 1
      · exact ⟨S, hS, hg.trans h1⟩
      have hnu : ¬ IsUnit (n : ℤ) := by rw [Int.isUnit_iff]; omega
      obtain ⟨d, hd, hPd⟩ := hP (n : ℤ) hnu
      have hg' : ((insert d S).image Int.natAbs).gcd id = Nat.gcd d.natAbs n := by
        rw [image_insert, gcd_insert, hg]; rfl
      have hle : Nat.gcd d.natAbs n ≤ n := Nat.gcd_le_right _ (by omega)
      have hne : Nat.gcd d.natAbs n ≠ n := fun h => hd (by
        have := Nat.gcd_dvd_left d.natAbs n
        rw [h] at this
        exact Int.ofNat_dvd_left.mpr this)
      have hpos : Nat.gcd d.natAbs n ≠ 0 := (Nat.gcd_pos_of_pos_right _ (by omega)).ne'
      exact ih _ (by omega) (insert d S) (fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact hPd
        · exact hS x hx) hg' hpos
  obtain ⟨d₀, hd₀, hP₀⟩ := hP 0 not_isUnit_zero
  have hd0 : d₀ ≠ 0 := fun h => hd₀ (by rw [h])
  refine key d₀.natAbs {d₀} (fun x hx => by rw [mem_singleton.mp hx]; exact hP₀) ?_
    (Int.natAbs_ne_zero.mpr hd0)
  rw [image_singleton, gcd_singleton, normalize_eq]; rfl

lemma bc_supp_bound (e : Fin 4 → ℤ → ℕ) (he : ∀ i, FibFinWord (e i)) :
    ∃ E : ℕ, ∀ i t, e i t ≠ 0 → -(E : ℤ) ≤ t ∧ t < E := by
  have hS : (⋃ i, Function.support (e i)).Finite := Set.finite_iUnion fun i => (he i).2.2
  obtain ⟨N, hN⟩ := (hS.image fun t : ℤ => |t|).bddAbove
  refine ⟨N.toNat + 1, fun i t ht => ?_⟩
  have : |t| ≤ N := hN ⟨t, Set.mem_iUnion.mpr ⟨i, ht⟩, rfl⟩
  rw [abs_le] at this
  omega

/-- `distZ` is even. Copied from `GelfondSarnak.PisotNumeration.cchar_distZ_neg` (PisotNumeration/CCharBox.lean). -/
lemma bc_distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  unfold distZ
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    rw [Int.cast_neg] at h
    calc _ ≤ |-x - -(round x : ℝ)| := h
      _ = |x - round x| := by rw [← abs_neg]; ring_nf
  · have h := round_le x (-(round (-x)))
    rw [Int.cast_neg] at h
    calc _ ≤ |x - -(round (-x) : ℝ)| := h
      _ = |-x - round (-x)| := by rw [← abs_neg]; ring_nf

lemma bc_distZ_natAbs (d : ℤ) (θ : ℝ) : distZ ((d.natAbs : ℝ) * θ) = distZ (θ * d) := by
  rw [Nat.cast_natAbs, mul_comm θ]
  rcases abs_choice (d : ℝ) with h | h
  · rw [Int.cast_abs, h]
  · rw [Int.cast_abs, h, neg_mul, bc_distZ_neg]

/-! ### The bound of order one with the frequency `θ₀` -/

/-- The bound of order one for the defect `d` with rate `lam`. -/
def BcOneBound (m : ℕ) (F : (Fin m → ℕ) → ℤ) (R : ℕ) (d : ℤ) (lam : ℝ) : Prop :=
  ∀ M C₁ : ℝ, ∃ C : ℝ, ∀ (W : ℕ) (θ : Fin (R + 1) → ℝ)
    (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ), (∀ s v v', ‖bb s v v'‖ ≤ 1) →
    ∀ (Θ : Type) [MeasurableSpace Θ] (η : Measure Θ) [IsFiniteMeasure η],
      η Set.univ ≤ ENNReal.ofReal M →
    ∀ off : Θ → Fin (R + 1) → ℝ, Measurable off → (∀ᵐ ϑ ∂η, off ϑ 0 = 0) →
      (∀ j : Fin (R + 1), j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
        η {ϑ | Int.fract (off ϑ j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹))) →
      ∫ ϑ, bcA1 m F W θ bb (off ϑ) ∂η ≤ C * Real.exp (-(lam * distZ (θ 0 * d) ^ 2 * W))

lemma bc_e_bound (R : ℕ) :
    (68 : ℝ) / 2 ^ (R + 20) ≤ 1 / (10 ^ 4 * ((R + 1 : ℕ) : ℝ)) := by
  have h1 : R < 2 ^ R := Nat.lt_two_pow_self
  have h2 : ((R : ℝ) + 1) ≤ 2 ^ R := by exact_mod_cast h1
  have h3 : (0 : ℝ) < 10 ^ 4 * ((R : ℝ) + 1) := by positivity
  have h4 : (2 : ℝ) ^ (R + 20) = 2 ^ R * 1048576 := by rw [pow_add]; norm_num
  push_cast
  rw [h4, div_le_div_iff₀ (by positivity) h3]
  nlinarith

/-- Paper: cllt:blockcube. Every defect of `bc_defect` (with depth `L ≥ L₀`) gives the bound
of order one. -/
lemma bc_defect_bound {m : ℕ} (F : (Fin m → ℕ) → ℤ) (R : ℕ) {d : ℤ} {Ln : ℕ}
    (hLn : 2 * (R + 20) + 4 + m + 1 + 2 * (R + 20) + 1 ≤ Ln)
    (hdat : BcDefectData m F Ln d) : ∃ lam : ℝ, 0 < lam ∧ BcOneBound m F R d lam := by
  set ee := R + 20
  obtain ⟨e, hfin, h1, h2, h3, hd⟩ := hdat
  obtain ⟨E₀, hE₀⟩ := bc_supp_bound e hfin
  set U' := 2 * ee + 4
  set U := U' + m + 1
  set E := E₀ + Ln + 1
  let p : BcPar := ⟨Ln, E, E + m + 2, U, U', e⟩
  have hsupp : ∀ i t, p.e i t ≠ 0 → -(p.E : ℤ) ≤ t ∧ t < p.E := fun i t ht => by
    have := hE₀ i t ht; simp only [p, E]; push_cast; omega
  have hok : ∀ κ, p.E₁ + 1 ≤ κ → BcOK m p κ := fun κ hκ =>
    bc_ok_mk p hfin hsupp h1 h2 h3 (by simp only [p]; omega) (by simp only [p]; omega)
      (by simp only [p, U, E]; omega) (by simp only [p, U]; omega) (by simp only [p]; omega)
      (by simp only [p, E]; omega) hκ
  obtain ⟨lam, hlam, hb⟩ := bc_one_defect F R ee p (p.E₁ + p.U + 2 * ee + 10) hok le_rfl
    (by simp only [p]; omega) (by simp only [p]; omega) (bc_e_bound R)
  refine ⟨lam, hlam, fun M C₁ => ?_⟩
  obtain ⟨C, hC⟩ := hb M C₁
  refine ⟨C, fun W θ bb hbb Θ _ η _ hηM off hoff h0 harc => ?_⟩
  have := hC W θ bb hbb Θ η hηM off hoff h0 harc
  have hdef : bcDef m F p = d := by simp only [bcDef, p]; exact hd.symm
  rwa [hdef] at this

/-- Paper: cllt:blockcube. The bound of order one with the frequency `θ₀`. -/
theorem bc_one_any {m : ℕ} (F : (Fin m → ℕ) → ℤ) (hspan : BlockSpan m F) (R : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M C₁ : ℝ, ∃ C : ℝ, ∀ (W : ℕ) (θ : Fin (R + 1) → ℝ)
      (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ), (∀ s v v', ‖bb s v v'‖ ≤ 1) →
      ∀ (Θ : Type) [MeasurableSpace Θ] (η : Measure Θ) [IsFiniteMeasure η],
        η Set.univ ≤ ENNReal.ofReal M →
      ∀ off : Θ → Fin (R + 1) → ℝ, Measurable off → (∀ᵐ ϑ ∂η, off ϑ 0 = 0) →
        (∀ j : Fin (R + 1), j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
          η {ϑ | Int.fract (off ϑ j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹))) →
        ∫ ϑ, bcA1 m F W θ bb (off ϑ) ∂η ≤ C * Real.exp (-(κ * distZ (θ 0) ^ 2 * W)) := by
  classical
  set L₀ := 2 * (R + 20) + 4 + m + 1 + 2 * (R + 20) + 1
  obtain ⟨S, hSP, hSg⟩ := bc_bezout (fun d => ∃ lam : ℝ, 0 < lam ∧ BcOneBound m F R d lam)
    fun D hD => by
      obtain ⟨L, hL, d, hd, hdat⟩ := bc_defect hspan hD L₀
      exact ⟨d, hd, bc_defect_bound F R hL hdat⟩
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hSg
  choose! lamf hlamf hbf using hSP
  set lam := S.inf' hSne lamf
  have hlam : 0 < lam := (Finset.lt_inf'_iff hSne).mpr hlamf
  have hlamle : ∀ d ∈ S, lam ≤ lamf d := fun d hd => Finset.inf'_le _ hd
  obtain ⟨Kg, hKg0, hKg⟩ := COst.costk_distZ_gcd (S.image Int.natAbs)
  rw [hSg] at hKg
  refine ⟨lam / (Kg ^ 2 + 1), by positivity, fun M C₁ => ?_⟩
  have hC := fun d hd => hbf d hd M C₁
  choose! Cf hCf using hC
  set C := S.sup' hSne fun d => max (Cf d) 0
  refine ⟨C, fun W θ bb hbb Θ _ η _ hηM off hoff h0 harc => ?_⟩
  obtain ⟨d₁, hd₁, hmax⟩ := S.exists_max_image (fun d => distZ (θ 0 * d)) hSne
  set ε := distZ (θ 0 * d₁)
  have hε0 : 0 ≤ ε := COst.costk_distZ_nonneg _
  have hθ : distZ (θ 0) ≤ Kg * ε := by
    have := hKg (θ 0) ε hε0 fun x hx => by
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rw [bc_distZ_natAbs]; exact hmax d hd
    simpa using this
  have hθ2 : distZ (θ 0) ^ 2 ≤ (Kg ^ 2 + 1) * ε ^ 2 := by
    have h0 := COst.costk_distZ_nonneg (θ 0)
    nlinarith [mul_nonneg hKg0 hε0]
  have key := hCf d₁ hd₁ W θ bb hbb Θ η hηM off hoff h0 harc
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hC1 : Cf d₁ ≤ C := (le_max_left _ _).trans (Finset.le_sup' (fun d => max (Cf d) 0) hd₁)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (Finset.le_sup' (fun d => max (Cf d) 0) hd₁)
  have hexp : Real.exp (-(lamf d₁ * ε ^ 2 * W)) ≤
      Real.exp (-(lam / (Kg ^ 2 + 1) * distZ (θ 0) ^ 2 * W)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hK1 : (0 : ℝ) < Kg ^ 2 + 1 := by positivity
    have : lam / (Kg ^ 2 + 1) * distZ (θ 0) ^ 2 ≤ lamf d₁ * ε ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
      calc lam * distZ (θ 0) ^ 2 ≤ lam * ((Kg ^ 2 + 1) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hθ2 hlam.le
        _ ≤ lamf d₁ * ((Kg ^ 2 + 1) * ε ^ 2) :=
            mul_le_mul_of_nonneg_right (hlamle d₁ hd₁) (by positivity)
        _ = lamf d₁ * ε ^ 2 * (Kg ^ 2 + 1) := by ring
    exact mul_le_mul_of_nonneg_right this hW0
  calc ∫ ϑ, bcA1 m F W θ bb (off ϑ) ∂η ≤ Cf d₁ * Real.exp (-(lamf d₁ * ε ^ 2 * W)) := key
    _ ≤ C * Real.exp (-(lamf d₁ * ε ^ 2 * W)) :=
        mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
    _ ≤ C * Real.exp (-(lam / (Kg ^ 2 + 1) * distZ (θ 0) ^ 2 * W)) :=
        mul_le_mul_of_nonneg_left hexp hC0

end GelfondSarnak.LocalLaws
