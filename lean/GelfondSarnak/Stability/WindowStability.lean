module

public import GelfondSarnak.Stability.SmallDenominator
public import GelfondSarnak.Stability.LargeDenominator

@[expose] public section

/-!
# Uniform stability of digit windows under short returns

The proof keeps both denominator alternatives, including affine parts
that lie exactly on digit boundaries. All constants are explicit; the
paper only requires dependence on the polynomial degree.
-/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial

/-- Paper: `a:grid-stability`, the complete counting form with explicit constant `80(s+1)`. -/
theorem window_stability_count {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (c v : ℝ) (g : ℝ[X]) (hgdeg : g.natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      80 * ((s : ℝ) + 1) * σ * L := by
  have hQpos : 0 < Q := by omega
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hσnonneg : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ 1 / Q).trans hσ
  have hR : 0 < B * Q ^ 3 := Nat.mul_pos hB (pow_pos hQpos _)
  obtain ⟨α, hden, happrox⟩ := exists_reduced_approximation v hR
  by_cases hsmall : (α.den : ℝ) ≤ 1 / (2 * (σ / Q))
  · have hdiv := approximation_denominator_dvd_shift hR v α b (σ / Q) hb hreturn happrox
      (stability_small_denominator_gap hQ hB α.den_pos hσ hsmall)
    have hcount := small_denominator_stability hQ hB hL hs c v g hgdeg α hden b hb hdiv happrox hg
    have hinv : 1 / (Q : ℝ) ^ 2 ≤ σ := by
      apply le_trans _ hσ
      apply one_div_le_one_div_of_le hQR
      nlinarith
    have hsmall' : 18 * (s : ℝ) * L / (Q : ℝ) ^ 2 ≤ 18 * (s : ℝ) * L * σ := by
      simpa only [div_eq_mul_inv, one_div, one_mul] using
        mul_le_mul_of_nonneg_left hinv (show 0 ≤ 18 * (s : ℝ) * L by positivity)
    have hcoef : 18 * (s : ℝ) ≤ 80 * ((s : ℝ) + 1) := by
      nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have hfinal := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hσnonneg) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    exact hcount.trans (hsmall'.trans (by nlinarith [hfinal]))
  · have hcount := large_denominator_stability hQ hB hL c v g α hden b hb hσ hσone
      (lt_of_not_ge hsmall) hreturn happrox hg
    have hcoef : (80 : ℝ) ≤ 80 * ((s : ℝ) + 1) := by
      nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    exact hcount.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hσnonneg) (Nat.cast_nonneg L : (0 : ℝ) ≤ L))

/-- Paper: `a:grid-stability`, the full normalized window stability estimate, uniformly on digit
boundaries. -/
theorem window_stability {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (c v : ℝ) (g : ℝ[X]) (hgdeg : g.natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) /
      L ≤ 80 * ((s : ℝ) + 1) * σ := by
  have hLpos : 0 < L := (Nat.mul_pos (pow_pos (by omega : 0 < Q) 6) hB).trans_le hL
  exact (div_le_iff₀ (by exact_mod_cast hLpos : (0 : ℝ) < L)).2
    (window_stability_count hQ hB hL hs c v g hgdeg hσ hσone b hb hreturn hg)

/-- Paper: `a:grid-stability`, the translated assertion for arbitrary real translates of the
observation interval. -/
theorem window_stability_translated {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (c v r : ℝ) (g : ℝ[X]) (hgdeg : g.natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    (((Finset.Ico 0 (L : ℤ)).filter fun y : ℤ =>
      windowReadout Q ((perturbedAffine c v g).eval ((y : ℝ) + r)) ≠
        windowReadout Q ((perturbedAffine c v g).eval (((y + b : ℤ) : ℝ) + r))).card : ℝ) /
      L ≤ 80 * ((s : ℝ) + 1) * σ := by
  let g' := g.comp (Polynomial.X + Polynomial.C r)
  have hg'deg : g'.natDegree ≤ s := by
    have hinner : (Polynomial.X + Polynomial.C r : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left g.natDegree hinner).trans (by simpa only [Nat.mul_one] using hgdeg))
  have hg' : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g'.eval y| ≤ 1 / (Q : ℝ) ^ 10 := by
    intro y hy
    have hmem : y + r ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r) := by
      constructor <;> linarith [hy.1, hy.2]
    simpa only [g', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      using hg _ hmem
  have heval (x : ℝ) : (perturbedAffine (c + v * r) v g').eval x =
      (perturbedAffine c v g).eval (x + r) := by
    simp only [eval_perturbedAffine, g', Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hcount := window_stability hQ hB hL hs (c + v * r) v g' hg'deg hσ hσone b hb hreturn hg'
  simpa only [polynomialWindowChanges, heval] using hcount

end GelfondSarnak.Stability
