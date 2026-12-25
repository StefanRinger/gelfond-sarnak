import GelfondSarnak.PisotNumeration.COstSBoxRep

/-!
# Ostrowski sampling: short intervals, enlarging intervals, counted boxes

Paper, proof of Proposition `c:ostrowski-sampling`: intervals shorter than the box threshold
are represented by the empty data measure with the trivial error `|J|/Y`; a box inside `J`
missing at most one point costs `1/Y` more; with the counts of the deleted points the box error
is `e₀ + 2 G/Y + W_max T/Y + 1/Y`.

* `costs_rep_empty`, `costs_rep_insert`;
* `costs_rep_counted`: the representation on `J` from one box with counted deletions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- Short intervals: the empty data measure, error `#J/Y`. -/
theorem costs_rep_empty {sh : COstLShape} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    (holh : OstrowskiLocalHypotheses a sh ε N (costsEmpty sh)) (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) : COstCharLocalRep a sh ε N k θ en Y G J (J.card / Y) := by
  refine ⟨costsEmpty sh, holh, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (costsEmpty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. -/
theorem costs_rep_insert {sh : COstLShape} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J J' : Finset ℕ} {err : ℝ}
    (h : COstCharLocalRep a sh ε N k θ en Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    COstCharLocalRep a sh ε N k θ en Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      Prod.fst (costlUpperV a sh ε N) (f ι)
      (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j))))
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  calc ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y + (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖
      ≤ ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ + ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖ := by
        rw [add_sub_assoc]; exact norm_add_le _ _
    _ ≤ (J' \ J).card / Y + err := add_le_add h2 hb
    _ = err + (J' \ J).card / Y := add_comm _ _

open Classical in
/-- Paper: c:ostrowski-sampling, the representation on `J` from one box `[A₀, A₀ + L) ⊆ J`
(missing at most one point of `J`) with `G` grid-bad and `T` high-word-change points. -/
theorem costs_rep_counted (hb : Bounded a A) {sh : COstLShape} {ε N : ℝ} {k : ℕ}
    {θ : ℕ → ℝ} (hQ : (A : ℝ) + 1 < costlQ ε N) (hH : 1 ≤ costlH ε) {Jt : ℕ}
    (hHJ : costlH ε ≤ Jt) (hJ : Jt ≤ costlH ε + costlUpperCount sh ε) {Y : ℝ} (hY : 0 < Y)
    (pp : COstSPoly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hOLH : OstrowskiLocalHypotheses a sh ε N
      (costsData a pp (csmp3Jg A₀ L bad) U Y hY.le w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (costlT ε N) pp.Bp (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈costlQ ε N ^ (5 : ℕ)⌉₊)
    (hVN : ∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat = costsAct a pp θ Q₀ (A₀ + n))
    (J : Finset ℕ) (hJsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ J)
    (hJdiff : (J \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card ≤ 1)
    {GB TC : ℝ}
    (hGB : (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad a pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) ≤ GB)
    (hTC : (((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
      (costlh a ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) ≤ TC) :
    COstCharLocalRep a sh ε N k θ pp.jj Y G J (e₀ + 2 * GB / Y + Wmax * TC / Y + 1 / Y) := by
  have h1 := costs_box_rep hb hQ hH hHJ hJ hY.le pp Q₀ hQ₀ A₀ hA₀ L bad U w hw hWmax hOLH htr
    hR hVN G hG hGact
  have h2 := costs_rep_insert h1 hJsub hY hG
  refine costs_rep_mono h2 ?_
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have e1 : 2 * (((Finset.range L).filter (fun n : ℕ =>
      costsGridBad a pp ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt (A₀ + n))).card : ℝ) / Y ≤ 2 * GB / Y := by
    gcongr
  have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => costsTermChange a pp
      (costlh a ε N Jt) (⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N) (A₀ + n))).card : ℝ) / Y ≤
      Wmax * TC / Y := by gcongr
  have e3 : ((J \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y ≤
      1 / Y := by
    gcongr
    exact_mod_cast hJdiff
  linarith

end GelfondSarnak.PisotNumeration.COst
