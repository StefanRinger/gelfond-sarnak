import GelfondSarnak.LocalLaws.MixedLargeQTNum

/-!
# Mixed character bounds, case Q: the exceptional frequencies of one test

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q": "In Type II fix `m_1, x` and vary `(m_g, y')`, in Type I fix
`m_1, x` and vary `y'`. … By the congruence estimate, since `Y` and each varied `M` are at least
`N^{K^{11}}`, the exceptional proportion with `β ∈ ℤ` for some test and multiplier is
`O_s(Q^{151} N^{-1/(10^4(s+1)^4)}) = O(Q^{-100})`."

For a valid test `τ` and a nonzero frequency `a = j − j'` (`j, j' < A`):

* `qt_countI` (Type I): `#{y ∈ G : a β_τ(y) ∈ ℤ} ≤ (s − 1)(⌊Y/Q^{41}⌋ + 1)`;
* `qt_countII` (Type II): `∑_{m₂ ∈ [M, 2M)} #{y ∈ G(m₂) : a β_τ(m₂, y) ∈ ℤ} ≤
  ℓ^{(s−1)s} s (⌊M/ℓ₂⌋ + 1) Y + M (s − 1)(⌊Y/ℓ⌋ + 1)`, `ℓ = Q^{41}`, `ℓ₂ = Q^{41((s−1)s+1)}`.

Both combine the polynomial form of the phase (`qtPoly`), the position of the denominators
`qt_coef_den` and the congruence estimates `qt_interval_count`, `qt_pair_count`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Polynomial

theorem qtE_coeff_all (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ : ℕ) (m : ℤ) :
    (qtE P B₀ m).coeff (P.natDegree - 1) =
      (P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (m : ℚ) ^ P.natDegree := by
  by_cases hm : m = 0
  · subst hm
    simp [qtE, zero_pow (show P.natDegree ≠ 0 by omega)]
  · exact qtE_coeff P hP1 B₀ hm

theorem qtPoly_coeff_all (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ q s : ℕ) (ε N : ℝ)
    {ng : ℕ} (g₀ : Fin ng) (mv : Fin ng → ℤ) (τ : Fin ng × ℕ × ℤ × ℤ) (a : ℚ) :
    (C a * qtPoly P B₀ q s ε N g₀ mv τ).coeff (P.natDegree - 1) =
      a * ((τ.2.2.1 : ℚ) * (mixedQD0 q s ε N : ℚ) / ((mixedQRadix q ε N ^ τ.2.1 : ℕ) : ℚ) *
          ((P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (mv τ.1 : ℚ) ^ P.natDegree) +
        (τ.2.2.2 : ℚ) * (mixedQD0 q s ε N : ℚ) / (mixedQTstar q s ε N : ℚ) *
          ((P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (mv g₀ : ℚ) ^ P.natDegree)) := by
  unfold qtPoly
  rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, qtE_coeff_all P hP1 B₀,
    qtE_coeff_all P hP1 B₀]

/-- `L₀ = B₀ A` as an integer. -/
def qtL0 (P : Polynomial ℚ) (B₀ : ℕ) : ℤ := ((B₀ : ℚ) * P.leadingCoeff).num

theorem qtL0_cast (P : Polynomial ℚ) (B₀ : ℕ) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) :
    ((qtL0 P B₀ : ℤ) : ℚ) = (B₀ : ℚ) * P.leadingCoeff :=
  Rat.coe_int_num_of_den_eq_one (hB P.natDegree)

theorem qtL0_ne (P : Polynomial ℚ) (hlead : 0 < P.leadingCoeff) (B₀ : ℕ) (hB0 : 1 ≤ B₀)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) : qtL0 P B₀ ≠ 0 := by
  intro h
  have h1 := qtL0_cast P B₀ hB
  rw [h, Int.cast_zero] at h1
  have : (0 : ℚ) < (B₀ : ℚ) * P.leadingCoeff :=
    mul_pos (by exact_mod_cast (show 0 < B₀ by omega)) hlead
  linarith

/-- The coefficient identity `a (k D/Q^h · s L m₁^s + l D/T_* · s L m₂^s) =
a s L (k D/Q^h m₁^s + l/R m₂^s)` for `T_* = D R`. -/
theorem qt_coeff_ident {D R T Qh : ℚ} (hR : R ≠ 0) (hD : D ≠ 0) (hQh : Qh ≠ 0)
    (hT : T = D * R) (a k l s L m1 m2 : ℚ) :
    a * (k * D / Qh * (s * L * m1) + l * D / T * (s * L * m2)) =
      a * s * L * (k * D / Qh * m1 + l / R * m2) := by
  rw [hT]; field_simp

/-- The tests of the reference group as hypotheses of `qt_coef_den`. -/
theorem qt_htest_of_valid (sh : MixedQShape) (ε N : ℝ) (τ : Fin sh.ng × ℕ × ℤ × ℤ)
    (hv : qtValid sh ε N τ) (hfirst : τ.1 = sh.g₀) :
    (τ.2.2.2 = 0 ∧ τ.2.2.1 ≠ 0 ∧ |τ.2.2.1| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 30 ∧
        mixedQHstar sh.q sh.s ε N ≤ τ.2.1 + 8) ∨
      (τ.2.2.2 ≠ 0 ∧ |τ.2.2.1| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 8 ∧
        |τ.2.2.2| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 8 ∧
        (τ.2.2.1 = 0 ∨ τ.2.1 + 9 ≤ mixedQHstar sh.q sh.s ε N ∨
          mixedQHstar sh.q sh.s ε N + 9 ≤ τ.2.1)) := by
  rcases hv with ⟨⟨_, habs⟩, hl, hk, hkQ⟩ | ⟨hnf, hk, hl, hkQ, hlQ⟩
  · refine Or.inl ⟨hl, hk, hkQ, ?_⟩
    have := (abs_le.1 habs).1
    omega
  · refine Or.inr ⟨hl, hkQ, hlQ, Or.inr ?_⟩
    have h8 : ¬ |(τ.2.1 : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8 := fun h => hnf ⟨hfirst, h⟩
    rw [abs_le] at h8
    omega

/-- The tests of a nonreference group: `l ≠ 0`, `|l| ≤ Q^8`. -/
theorem qt_htest_of_valid_ne (sh : MixedQShape) (ε N : ℝ) (τ : Fin sh.ng × ℕ × ℤ × ℤ)
    (hv : qtValid sh ε N τ) (hne : τ.1 ≠ sh.g₀) :
    τ.2.2.2 ≠ 0 ∧ |τ.2.2.2| ≤ (mixedQRadix sh.q ε N : ℤ) ^ 8 := by
  rcases hv with ⟨⟨hf, _⟩, _⟩ | ⟨_, _, hl, _, hlQ⟩
  · exact absurd hf hne
  · exact ⟨hl, hlQ⟩

theorem qt_abs_sub_lt {j j' A Q : ℕ} (hj : j < A) (hj' : j' < A) (hA : A ≤ Q ^ 40) :
    |((j : ℤ) - j')| ≤ (Q : ℤ) ^ 40 := by
  have : ((A : ℕ) : ℤ) ≤ (Q : ℤ) ^ 40 := by exact_mod_cast hA
  rw [abs_le]; constructor <;> omega

theorem qtA_le (q : ℕ) (ε N : ℝ) : qtA q ε N ≤ mixedQRadix q ε N ^ 40 := Nat.div_le_self _ _

/-- The window threshold: `ℓ^{(s−1)s} ≤ Θ` and `ℓ^{(s−1)s} ℓ₂^{s(s+1)} ≤ Θ`. -/
theorem qt_window_le_theta {Q : ℕ} (hQ : 1 ≤ Q) (s : ℕ) :
    (Q ^ 41) ^ ((s - 1) * (s - 1 + 1)) * (Q ^ (41 * ((s - 1) * (s - 1 + 1) + 1))) ^ (s * (s + 1))
      ≤ Q ^ qtE0 s := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right hQ ?_
  have := qtE0_ge s
  nlinarith

/-! ## Type I -/

/-- Paper: `cllt:mixed-tests`, case Q, Type I: for a valid test and a nonzero frequency
`a = j − j'`, the number of retained `y` with `a β_τ(y) ∈ ℤ` is `≤ (s − 1)(⌊Y/Q^{41}⌋ + 1)`. -/
theorem qt_countI (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (B₀ : ℕ) (hB0 : 1 ≤ B₀) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (q : ℕ) (hq : 2 ≤ q)
    (cs : MixedShapeConsts) {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N)
    (hQ2 : 2 ≤ mixedQRadix q ε N) (hτ1 : 1 ≤ N ^ (1 / 8 : ℝ))
    (hτR : (N ^ (1 / 8 : ℝ)) ^ 2 ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N (1 / 4))
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁)
    (hkey : 2 * (mixedQRadix q ε N : ℝ) ^ 78 * P.natDegree * |((qtL0 P B₀ : ℤ) : ℝ)| *
      ((m₁ ^ P.natDegree : ℕ) : ℝ) * ((mixedQRadix q ε N ^ qtE0 P.natDegree : ℕ) : ℝ) <
        N ^ (1 / 8 : ℝ))
    (x : ℤ) (Y : ℕ) (Gd : Finset ℤ) (hGd : Gd ⊆ Finset.Ico (Y : ℤ) (2 * Y))
    (τ : Fin (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).ng × ℕ × ℤ × ℤ)
    (hτ : qtValid (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N τ)
    {j j' : ℕ} (hj : j < qtA q ε N) (hj' : j' < qtA q ε N) (hjj : j ≠ j') :
    (Gd.filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
      (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀ (fun _ => (m₁ : ℤ)) x τ y).den =
        1)).card ≤ (P.natDegree - 1) * (Y / mixedQRadix q ε N ^ 41 + 1) := by
  classical
  set Q := mixedQRadix q ε N with hQ
  set f : Polynomial ℚ := C ((j : ℚ) - j') * qtPoly P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀ (fun _ => (m₁ : ℤ)) τ
    with hf
  have hfil : Gd.filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀
      (fun _ => (m₁ : ℤ)) x τ y).den = 1) =
      Gd.filter (fun y => (fun y' : ℤ => (f.eval (y' : ℚ)).den = 1) (y + x)) := by
    refine Finset.filter_congr fun y _ => ?_
    simp only [hf, qtBeta, eval_mul, eval_C]
  rw [hfil]
  refine (qt_count_shift (fun y' : ℤ => (f.eval (y' : ℚ)).den = 1) Gd Y hGd x).trans ?_
  have hℓ : 1 ≤ Q ^ 41 := Nat.one_le_pow _ _ (by omega)
  refine qt_interval_count hℓ (qtPoly_natDegree_le _ _ _ _ _ _ _ _ _ _) ?_ _ Y
  -- the denominator of the top coefficient
  set e := mixedQExp q ε N (1 / 4) with he
  set hs' := mixedQHstar q P.natDegree ε N with hhs
  have heh : e ≤ hs' := qt_e_le_hstar hP1 hε hsc
  have hQ0 : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hco : f.coeff (P.natDegree - 1) = ((((j : ℤ) - j' : ℤ)) : ℚ) * (P.natDegree : ℚ) * ((qtL0 P B₀ : ℤ) : ℚ) *
      ((m₁ ^ P.natDegree : ℕ) : ℚ) * ((τ.2.2.1 : ℚ) * ((Q ^ (hs' - e) : ℕ) : ℚ) / ((Q ^ τ.2.1 : ℕ) : ℚ) +
        (τ.2.2.2 : ℚ) / ((Q ^ e : ℕ) : ℚ)) := by
    rw [hf, qtPoly_coeff_all P hP1 B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs).g₀ _ τ, qtL0_cast P B₀ hB]
    have hT : (mixedQTstar q P.natDegree ε N : ℚ) = (mixedQD0 q P.natDegree ε N : ℚ) * ((Q ^ e : ℕ) : ℚ) := by
      exact_mod_cast (qt_D0_mul_R hP1 hε hsc).symm
    rw [qt_coeff_ident (by positivity) (by unfold mixedQD0; positivity) (by positivity) hT]
    unfold mixedQD0
    push_cast
    ring
  rw [hco]
  have hθ := qt_coef_den (Q := Q) (e := e) (hs := hs') (h := τ.2.1) hQ2 heh
    (qtL0_ne P hlead B₀ hB0 hB) hP1 (Nat.one_le_pow _ _ (by omega))
    (a := (j : ℤ) - j') (k := τ.2.2.1) (l := τ.2.2.2) (by omega)
    (qt_abs_sub_lt hj hj' (qtA_le q ε N)) hτ1 hτR hkey
    (qt_htest_of_valid (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N τ hτ
      (Fin.ext (by have h1 : (τ.1 : ℕ) < 1 := τ.1.isLt; show (τ.1 : ℕ) = 1 - 1; omega)))
  refine lt_of_le_of_lt ?_ hθ
  have := qt_window_le_theta (show 1 ≤ Q by omega) P.natDegree
  refine le_trans ?_ this
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by omega))))

/-! ## Type II -/

theorem qt_vec2_zero (a b : ℤ) (i : Fin 2) (h : (i : ℕ) = 0) : (![a, b] : Fin 2 → ℤ) i = a := by
  have : i = 0 := Fin.ext h
  subst this; rfl

theorem qt_vec2_one (a b : ℤ) (i : Fin 2) (h : (i : ℕ) = 1) : (![a, b] : Fin 2 → ℤ) i = b := by
  have : i = 1 := Fin.ext h
  subst this; rfl

/-- Paper: `cllt:mixed-tests`, case Q, Type II: for a valid test and a nonzero frequency
`a = j − j'`, the number of pairs `(m₂, y)` with `a β_τ(m₂, y) ∈ ℤ`, summed over
`m₂ ∈ [M, 2M)`, is at most `ℓ^{(s−1)s} s (⌊M/ℓ₂⌋ + 1) Y + M (s − 1)(⌊Y/ℓ⌋ + 1)`. -/
theorem qt_countII (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (B₀ : ℕ) (hB0 : 1 ≤ B₀) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (q : ℕ) (hq : 2 ≤ q)
    (cs : MixedShapeConsts) {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N)
    (hQ2 : 2 ≤ mixedQRadix q ε N) (hτ1 : 1 ≤ N ^ (1 / 8 : ℝ))
    (hτR : (N ^ (1 / 8 : ℝ)) ^ 2 ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N (1 / 4))
    (m₁ : ℕ)
    (hkey : 2 * (mixedQRadix q ε N : ℝ) ^ 78 * P.natDegree * |((qtL0 P B₀ : ℤ) : ℝ)| *
      ((1 : ℕ) : ℝ) * ((mixedQRadix q ε N ^ qtE0 P.natDegree : ℕ) : ℝ) < N ^ (1 / 8 : ℝ))
    (x : ℤ) (M Y : ℕ) (Gd : ℕ → Finset ℤ) (hGd : ∀ m₂, Gd m₂ ⊆ Finset.Ico (Y : ℤ) (2 * Y))
    (τ : Fin (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).ng × ℕ × ℤ × ℤ)
    (hτ : qtValid (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N τ)
    {j j' : ℕ} (hj : j < qtA q ε N) (hj' : j' < qtA q ε N) (hjj : j ≠ j') :
    ∑ m₂ ∈ Finset.Ico M (2 * M), ((Gd m₂).filter (fun y => (((j : ℚ) - j') *
      qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀
        ![(m₁ : ℤ), (m₂ : ℤ)] x τ y).den = 1)).card ≤
      (mixedQRadix q ε N ^ 41) ^ ((P.natDegree - 1) * (P.natDegree - 1 + 1)) *
          (P.natDegree * (M / mixedQRadix q ε N ^ (41 * ((P.natDegree - 1) *
            (P.natDegree - 1 + 1) + 1)) + 1)) * Y +
        M * ((P.natDegree - 1) * (Y / mixedQRadix q ε N ^ 41 + 1)) := by
  classical
  set Q := mixedQRadix q ε N with hQ
  have hgm : ∀ m : ℤ, (![(m₁ : ℤ), m] : Fin 2 → ℤ) (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ = m := fun m => rfl
  set f : ℕ → Polynomial ℚ := fun m =>
    C ((j : ℚ) - j') * qtPoly P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m : ℤ)] τ with hf
  have hterm : ∀ m₂ ∈ Finset.Ico M (2 * M), ((Gd m₂).filter (fun y => (((j : ℚ) - j') *
      qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m₂ : ℤ)] x τ y).den = 1)).card ≤
      ((Finset.Ico ((Y : ℤ) + x) ((Y : ℤ) + x + Y)).filter
        (fun y' : ℤ => ((f m₂).eval (y' : ℚ)).den = 1)).card := by
    intro m₂ _
    have hfil : (Gd m₂).filter (fun y => (((j : ℚ) - j') *
        qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m₂ : ℤ)] x τ y).den = 1) =
        (Gd m₂).filter (fun y => (fun y' : ℤ => ((f m₂).eval (y' : ℚ)).den = 1) (y + x)) := by
      refine Finset.filter_congr fun y _ => ?_
      simp only [hf, qtBeta, eval_mul, eval_C]
    rw [hfil]
    exact qt_count_shift (fun y' : ℤ => ((f m₂).eval (y' : ℚ)).den = 1) (Gd m₂) Y (hGd m₂) x
  refine (Finset.sum_le_sum hterm).trans ?_
  -- parameters
  set e := mixedQExp q ε N (1 / 4) with he
  set hs' := mixedQHstar q P.natDegree ε N with hhs
  have heh : e ≤ hs' := qt_e_le_hstar hP1 hε hsc
  have hQ0 : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hT : (mixedQTstar q P.natDegree ε N : ℚ) = (mixedQD0 q P.natDegree ε N : ℚ) * ((Q ^ e : ℕ) : ℚ) := by
    exact_mod_cast (qt_D0_mul_R hP1 hε hsc).symm
  have hℓ : 1 ≤ Q ^ 41 := Nat.one_le_pow _ _ (by omega)
  have hℓ₂ : 1 ≤ Q ^ (41 * ((P.natDegree - 1) * (P.natDegree - 1 + 1) + 1)) := Nat.one_le_pow _ _ (by omega)
  have hwin := qt_window_le_theta (show 1 ≤ Q by omega) P.natDegree
  have hL₀ := qtL0_ne P hlead B₀ hB0 hB
  have haQ := qt_abs_sub_lt hj hj' (qtA_le q ε N)
  have ha0 : ((j : ℤ) - j') ≠ 0 := by omega
  obtain ⟨i, h, k, l⟩ := τ
  by_cases hi : (i : ℕ) = 1
  swap
  · -- the other group: `c = a s L₀ (l/R)`, `c₀ = a k D₀/Q^h s L₀ m₁^s`
    have hne : ((i, h, k, l) : Fin (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).ng × ℕ × ℤ × ℤ).1 ≠ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ := by
      intro h0
      have := congrArg Fin.val h0
      exact hi (this.trans rfl)
    have hi2 : (i : ℕ) < 2 := i.isLt
    obtain ⟨hl0, hlQ⟩ := qt_htest_of_valid_ne (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N (i, h, k, l) hτ hne
    have hθ := qt_coef_den (Q := Q) (e := e) (hs := hs') (h := h) hQ2 heh hL₀ hP1 le_rfl
      (a := (j : ℤ) - j') (k := 0) (l := l) ha0 haQ hτ1 hτR hkey
      (Or.inr ⟨hl0, by simp, hlQ, Or.inl rfl⟩)
    refine qt_pair_count hP1 hℓ hℓ₂ f (fun m => qtPoly_natDegree_le _ _ _ _ _ _ _ _ _ _)
      ((((j : ℤ) - j' : ℤ)) * (P.natDegree : ℚ) * ((qtL0 P B₀ : ℤ) : ℚ) * ((1 : ℕ) : ℚ) *
        (((0 : ℤ) : ℚ) * ((Q ^ (hs' - e) : ℕ) : ℚ) / ((Q ^ h : ℕ) : ℚ) +
          (l : ℚ) / ((Q ^ e : ℕ) : ℚ)))
      ((((j : ℤ) - j' : ℤ)) * (P.natDegree : ℚ) * ((qtL0 P B₀ : ℤ) : ℚ) *
        ((k : ℚ) * ((Q ^ (hs' - e) : ℕ) : ℚ) / ((Q ^ h : ℕ) : ℚ) * (m₁ : ℚ) ^ P.natDegree))
      ?_ (lt_of_le_of_lt hwin hθ) M Y _
    intro m
    rw [hf]
    dsimp only
    rw [qtPoly_coeff_all P hP1 B₀ q P.natDegree ε N
      (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m : ℤ)] (i, h, k, l),
      qtL0_cast P B₀ hB, hgm]
    have h0 : (![(m₁ : ℤ), (m : ℤ)] : Fin 2 → ℤ) i = m₁ := qt_vec2_zero _ _ i (by omega)
    dsimp only
    rw [h0]
    rw [qt_coeff_ident (by positivity) (by unfold mixedQD0; positivity) (by positivity) hT]
    unfold mixedQD0
    push_cast
    ring
  · -- the reference group: `c = a s L₀ (k D₀/Q^h + l/R)`, `c₀ = 0`
    have hfirst : ((i, h, k, l) : Fin (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).ng × ℕ × ℤ × ℤ).1 = (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ := Fin.ext (hi.trans rfl)
    have hθ := qt_coef_den (Q := Q) (e := e) (hs := hs') (h := h) hQ2 heh hL₀ hP1 le_rfl
      (a := (j : ℤ) - j') (k := k) (l := l) ha0 haQ hτ1 hτR hkey
      (qt_htest_of_valid (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N (i, h, k, l) hτ hfirst)
    refine qt_pair_count hP1 hℓ hℓ₂ f (fun m => qtPoly_natDegree_le _ _ _ _ _ _ _ _ _ _)
      ((((j : ℤ) - j' : ℤ)) * (P.natDegree : ℚ) * ((qtL0 P B₀ : ℤ) : ℚ) * ((1 : ℕ) : ℚ) *
        ((k : ℚ) * ((Q ^ (hs' - e) : ℕ) : ℚ) / ((Q ^ h : ℕ) : ℚ) + (l : ℚ) / ((Q ^ e : ℕ) : ℚ)))
      0 ?_ (lt_of_le_of_lt hwin hθ) M Y _
    intro m
    rw [hf]
    dsimp only
    rw [qtPoly_coeff_all P hP1 B₀ q P.natDegree ε N
      (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs).g₀ ![(m₁ : ℤ), (m : ℤ)] (i, h, k, l),
      qtL0_cast P B₀ hB, hgm]
    have h1 : (![(m₁ : ℤ), (m : ℤ)] : Fin 2 → ℤ) i = m := qt_vec2_one _ _ i hi
    dsimp only
    rw [h1]
    rw [qt_coeff_ident (by positivity) (by unfold mixedQD0; positivity) (by positivity) hT]
    unfold mixedQD0
    push_cast
    ring

end GelfondSarnak.LocalLaws
