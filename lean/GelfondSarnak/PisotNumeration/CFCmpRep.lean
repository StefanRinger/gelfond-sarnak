import GelfondSarnak.PisotNumeration.CFLocMain
import GelfondSarnak.PisotNumeration.CMatKFinal
import GelfondSarnak.PisotNumeration.CCharBox

/-!
# Local representations with arbitrary lower values, and the centred box bound

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "The centred local
theorem gives Type I `Y N^{-σ}` and averaged maximal Type II `M² Y N^{-σ}`, for fixed `σ > 0`."

* `CFCmpLocalRep`: the local representation of `Y^{-1} ∑_{y ∈ J} G(y)` by a data measure
  satisfying the local hypotheses of `c:pisot-local`, exactly as `CCharLocalRep`, but with an
  arbitrary family of lower values `Fl` (for the comparison: the centred finite-state lower values
  `cflocLowerValue` of `c:pisot-lower-elimination`);
* `cfcmp_rep_of_cchar`: the scalar representations are the special case of the digit-sum lower
  values;
* `cfcmp_box_of_rep`: from the centred local theorem `cfloc_theorem cmat_cube_theorem`
  (unconditional up to `WeakFiniteness`), every such representation with a centred retained entry
  gives `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c₄} + err)`;
* `cfcmp_box_of_paths`: the same for a finite sum of representations (the path expansion of the
  proof: "There are fixed many terms, all coefficients of modulus at most one").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A local representation of `Y^{-1} ∑_{y ∈ J} G(y)` (Paper, c:pisot-local, the data of
c:arithmetic-sampling) with arbitrary lower values `Fl`. -/
def CFCmpLocalRep (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ)
    (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, PisotLocalHypotheses c sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
        (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι) Fl‖ ≤ err

/-- The scalar representations of the proof of c:pisot-character are representations with the
digit-sum lower values. -/
theorem cfcmp_rep_of_cchar {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ}
    {θ : ℕ → ℝ} {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err : ℝ}
    (h : CCharLocalRep c sh ε N k θ en Y G J err) :
    CFCmpLocalRep c sh ε N k (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i)
      Y G J err := h

/-- Weakening the error of a representation. -/
theorem cfcmp_rep_mono {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ}
    {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ} {err err' : ℝ}
    (h : CFCmpLocalRep c sh ε N k Fl Y G J err) (he : err ≤ err') :
    CFCmpLocalRep c sh ε N k Fl Y G J err' := by
  obtain ⟨data, hd, tw, htw, f, hf, term, ht, hc⟩ := h
  exact ⟨data, hd, tw, htw, f, hf, term, ht, hc.trans he⟩

/-- Changing the function on the interval only. -/
theorem cfcmp_rep_congr {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ}
    {Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ} {Y : ℝ} {G G' : ℕ → ℂ} {J : Finset ℕ} {err : ℝ}
    (h : CFCmpLocalRep c sh ε N k Fl Y G J err) (hG : ∀ y ∈ J, G y = G' y) :
    CFCmpLocalRep c sh ε N k Fl Y G' J err := by
  obtain ⟨data, hd, tw, htw, f, hf, term, ht, hc⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, ht, ?_⟩
  rwa [← Finset.sum_congr rfl hG]

/-- Paper: proof of c:finite-state-comparison, the local saving in one box. For a fixed shape,
frame, lower translates and twist degree, the centred local theorem (`c:pisot-lower-elimination`
with `c:matrix-cube`) turns every local representation with centred finite-state lower values
into `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c₄} + err)`. -/
theorem cfcmp_box_of_rep (hW : WeakFiniteness) (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m)
    (c : Fld β) (hc : 0 < (c : ℝ)) (Q : Type) [Fintype Q] [DecidableEq Q]
    (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β) (k nτ : ℕ)
    (τ : Fin nτ → ℕ) (D₁ : ℕ) (hD₁ : 1 ≤ D₁) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
        ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
        ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
          CFCmpLocalRep c sh ε N k
            (fun i j => cflocLowerValue c Fr sh.g₀ ε N τ D₁ L i (F i j)) Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err) := by
  obtain ⟨ε₀, hε₀, hloc⟩ := cfloc_theorem cmat_cube_theorem hW β hP hβ c hc Q Nm Fr sh k nτ τ D₁
    hD₁ hD₁c
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hb⟩ := hloc ε hε hεε₀
  refine ⟨C, c₄, N₀, hc₄, fun N hN L hL F hF hok E₀ hE₀ hcent Y G J err hY hrep => ?_⟩
  obtain ⟨data, hdata, tw, htw, f, hf, term, hterm, hclose⟩ := hrep
  have hmain := hb N hN data hdata L hL tw htw f hf F hF hok E₀ hE₀ hcent
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
        (fun i j => cflocLowerValue c Fr sh.g₀ ε N τ D₁ L i (F i j)) with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤ C * csampQ β ε N ^ (-c₄) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

/-- Paper: proof of c:finite-state-comparison ("There are fixed many terms"): a finite sum of
boxes, each bounded by `Y (C Q^{-c₄} + err_π)`, is bounded by `Y (#Π C Q^{-c₄} + ∑ err_π)`. -/
theorem cfcmp_box_of_paths {Pth : Type} [Fintype Pth] (G : Pth → ℕ → ℂ) (J : Finset ℕ) {Y A : ℝ}
    (err : Pth → ℝ) (hb : ∀ π, ‖∑ y ∈ J, G π y‖ ≤ Y * (A + err π)) :
    ‖∑ y ∈ J, ∑ π, G π y‖ ≤ Y * (Fintype.card Pth * A + ∑ π, err π) := by
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun π _ => hb π).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rfl

end GelfondSarnak.PisotNumeration
