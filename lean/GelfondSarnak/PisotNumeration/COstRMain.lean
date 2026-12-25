import GelfondSarnak.PisotNumeration.COstRNonres
import GelfondSarnak.PisotNumeration.COstMain

/-!
# Proposition c:ostrowski-resonance (The exact Ostrowski resonance)

Paper, Appendix `pisot.tex`, Proposition `c:ostrowski-resonance`, part of the Ostrowski
extension of master:C (ii)/(iii).

* `COstResonanceStatement`: c:ostrowski-resonance-formula for the five standard weights, uniform
  in the shifts `b_j ≥ 0`, the words `w`, the interval `I ⊆ [1, X]` and an additional
  progression `n ≡ ρ (mod M)` of fixed modulus `M` (the residue `ρ` is arbitrary): with
  `W_c(w)` (`Wlaw`, `g₀ = (m, d_α)`) and classes `c mod s!d_α`,
  `∑_{n∈I∩𝒫} h(n) ∏_{j∈S} 1_{z_α(V_j(n)) ≡ w_j (m)}
     = ∑_{c mod Bd_α} W_c(w) ∑_{n∈I∩𝒫, n≡c (Bd_α)} h(n) + O_m(X^{1-c_m})`.
  Proved as `costr_resonance_holds`.
* `costResonanceFormula_holds : COstResonanceFormula`: the committed statement of
  `COstStatement.lean` (no extra progression), derived with `M = 1`.
* `COstResonanceUniformLaw`, `costr_uniform_law_holds`: if `g₀ = 1`, or if `|S| ≤ s` and
  `(s_*, d_α) = 1`, the main term is `m^{-|S|} ∑_{n∈I∩𝒫} h(n)` (from `cost_resonance_uniform_one`
  and `cost_resonance_uniform_coprime`); `costr_uniform_one_law` is the case `g₀ = 1` with the
  choice of `j₀, r_*, s_*` made internally.

The residue identity c:ostrowski-residue-identity is `cost_residue_identity` (`COstResidue.lean`),
used through `costr_pointwise`. Neither `WeakFiniteness` nor GRH is used.

Conventions as in `COstResonanceFormula`: inputs `V_j(n) < 0` (finitely many `n`) are given the
score `z_α(0) = 0`; the error constant may depend on everything except `X`, the weight, the cut
(interval and residue), the shifts and the words.

Deviation from the paper's proof: the Fejér smoothing is the grid Fejér smoothing of
`c:table-modes` (`cfOrb_class_smooth`) at the scale `H = X^ε`, and the mode estimates use the
leading-coefficient minor arcs on whole initial segments (`cterm_dyadic_minor_unif`) with the
Diophantine bound `‖κα‖ ≫ 1/|κ|` of c:ostrowski-detection.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Targets

open Classical in
/-- Paper: c:ostrowski-resonance, c:ostrowski-resonance-formula, with an additional
progression of fixed modulus `M` ("The formula also permits an additional fixed progression. It
is uniform in all shifts."). -/
def COstResonanceStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (S : Finset ℕ), S.Nonempty → (P.natDegree = 1 → S.card = 1) →
    ∀ (m : ℕ), 1 ≤ m → ∀ (j₀ : ℕ) (r s : ℤ), ResChoice a (dAlpha a A) j₀ r s →
    ∀ (M : ℕ), 1 ≤ M →
      ∃ cm : ℝ, 0 < cm ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
          cut.modulus = M → ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
          |∑ n ∈ cut.indices ⌊X⌋₊, wt.value n * ∏ j ∈ S,
                (if (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD m] then (1 : ℝ) else 0) -
            ∑ c ∈ range (P.natDegree.factorial * dAlpha a A),
              Wlaw a A P S b m j₀ r s c w *
                ∑ n ∈ (cut.indices ⌊X⌋₊).filter
                    (fun n => n % (P.natDegree.factorial * dAlpha a A) = c), wt.value n| ≤
            C * X ^ (1 - cm)

open Classical in
/-- The real-valued sums of the statement, as complex sums of the indicators `costrInd`. -/
theorem costr_cast_lhs {a : ℕ → ℕ} {A : ℕ} (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (m j₀ : ℕ) (r s : ℤ) (w : ℕ → ℤ) (wt : ArithmeticWeight) (I : Finset ℕ) (T₁ : ℕ) :
    (((∑ n ∈ I, wt.value n * ∏ j ∈ S,
          (if (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD m] then (1 : ℝ) else 0) -
        ∑ c ∈ range T₁, Wlaw a A P S b m j₀ r s c w *
          ∑ n ∈ I.filter (fun n => n % T₁ = c), wt.value n : ℝ)) : ℂ) =
      ∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
        ∑ c ∈ range T₁, ((Wlaw a A P S b m j₀ r s c w : ℝ) : ℂ) *
          ∑ n ∈ I.filter (fun n => n % T₁ = c), (wt.value n : ℂ) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    costrInd, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

/-- Paper: c:ostrowski-resonance (Proposition "The exact Ostrowski resonance"),
c:ostrowski-resonance-formula, for the five standard weights, uniformly in the shifts, with an
additional progression of fixed modulus. -/
theorem costr_resonance_holds : COstResonanceStatement := by
  intro a A hb hdens P hP hP1 hlead S hS hS1 m hm j₀ r s hc M hM
  set d := dAlpha a A with hd
  set g := Nat.gcd m d with hgdef
  have hg : g ∣ d := Nat.gcd_dvd_right m d
  obtain ⟨c₁, C₁, hc₁, hc₁1, hC₁, hnr⟩ := costr_nonres hb hdens P hP hP1 hlead S hS hS1 m hm
  obtain ⟨cE, CE, hcE, hcE1, hCE, hres⟩ := costr_resonant hb hc P hP hP1 hlead S g hg M hM
  refine ⟨min c₁ cE, lt_min hc₁ hcE, C₁ + CE, fun X hX wt cut hlo hup hmod b w => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set T₁ := P.natDegree.factorial * d with hT₁
  set I := cut.indices ⌊X⌋₊ with hI
  rw [← Real.norm_eq_abs, ← Complex.norm_real, costr_cast_lhs]
  have hW : ∀ c, ((Wlaw a A P S b m j₀ r s c w : ℝ) : ℂ) =
      ((g : ℂ) / m) ^ S.card * cTermHaar (costrF a A P S b g j₀ r s c w) :=
    fun c => costr_wlaw_haar hb P S b m j₀ r s c w
  simp_rw [hW]
  have hprod : ∀ n : ℕ, ∏ j ∈ S, (((g : ℂ) / m) * costrInd g (z a (Vval P b j n).toNat) (w j)) =
      ((g : ℂ) / m) ^ S.card * ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) := by
    intro n; rw [prod_mul_distrib, prod_const]
  have hsplit : ∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
      ∑ c ∈ range T₁, ((g : ℂ) / m) ^ S.card * cTermHaar (costrF a A P S b g j₀ r s c w) *
        ∑ n ∈ I.filter (fun n => n % T₁ = c), (wt.value n : ℂ) =
      (∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
        ∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, (((g : ℂ) / m) *
          costrInd g (z a (Vval P b j n).toNat) (w j))) +
      ((g : ℂ) / m) ^ S.card *
        (∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) -
          ∑ c ∈ range T₁, cTermHaar (costrF a A P S b g j₀ r s c w) *
            ∑ n ∈ I.filter (fun n => n % T₁ = c), (wt.value n : ℂ)) := by
    simp_rw [hprod, mul_sub, mul_sum]
    ring_nf
  rw [hsplit]
  have hgm : ‖((g : ℂ) / m) ^ S.card‖ ≤ 1 := by
    rw [norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine pow_le_one₀ (by positivity) ?_
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_one hmR]
    exact_mod_cast Nat.gcd_le_left d hm
  have h1 := hnr X hX wt cut hlo hup b w
  have h2 := hres X hX wt cut hlo hup hmod b w
  have hp1 : X ^ (1 - c₁) ≤ X ^ (1 - min c₁ cE) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left c₁ cE])
  have hp2 : X ^ (1 - cE) ≤ X ^ (1 - min c₁ cE) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right c₁ cE])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ C₁ * X ^ (1 - c₁) + 1 * (CE * X ^ (1 - cE)) :=
        add_le_add h1 (mul_le_mul hgm h2 (norm_nonneg _) zero_le_one)
    _ ≤ C₁ * X ^ (1 - min c₁ cE) + 1 * (CE * X ^ (1 - min c₁ cE)) := by gcongr
    _ = (C₁ + CE) * X ^ (1 - min c₁ cE) := by ring

/-- Paper: c:ostrowski-resonance-formula, the committed statement `COstResonanceFormula`
(no additional progression). -/
theorem costResonanceFormula_holds : COstResonanceFormula := by
  intro a A hb hdens P hP hP1 hlead S hS hS1 m hm j₀ r s hc
  obtain ⟨cm, hcm, C, hC⟩ := costr_resonance_holds a A hb hdens P hP hP1 hlead S hS hS1 m hm
    j₀ r s hc 1 le_rfl
  refine ⟨cm, hcm, C, fun X hX wt lo up hlo hup b w => ?_⟩
  set cut : ProgressionCut := ⟨lo, up, 0, 1, le_rfl⟩ with hcut
  have hind : cut.indices ⌊X⌋₊ =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ up) := by
    ext n
    simp [ProgressionCut.indices, hcut, Int.modEq_one]
  have hcls : ∀ c, (cut.indices ⌊X⌋₊).filter
      (fun n => n % (P.natDegree.factorial * dAlpha a A) = c) =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ up ∧
        n % (P.natDegree.factorial * dAlpha a A) = c) := by
    intro c
    rw [hind, filter_filter]
    refine filter_congr fun n _ => ?_
    exact and_assoc
  have h := hC X hX wt cut hlo hup rfl b w
  simp_rw [hcls] at h
  rw [hind] at h
  exact h

/-- Paper: c:ostrowski-resonance, the uniform cases: "If `g₀ = 1`, the word law is uniform.
If `|S| ≤ s` and `(s_*, d_α) = 1`, it is uniform for every `m`." The formula with the uniform
law `W_c(w) = m^{-|S|}`, with an additional progression of fixed modulus. -/
def COstResonanceUniformLaw : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (S : Finset ℕ), S.Nonempty → (P.natDegree = 1 → S.card = 1) →
    ∀ (m : ℕ), 1 ≤ m → ∀ (j₀ : ℕ) (r s : ℤ), ResChoice a (dAlpha a A) j₀ r s →
    (Nat.gcd m (dAlpha a A) = 1 ∨ (S.card ≤ P.natDegree ∧ IsCoprime s (dAlpha a A : ℤ))) →
    ∀ (M : ℕ), 1 ≤ M →
      ∃ cm : ℝ, 0 < cm ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
          cut.modulus = M → ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
          |∑ n ∈ cut.indices ⌊X⌋₊, wt.value n * ∏ j ∈ S,
                (if (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD m] then (1 : ℝ) else 0) -
            (1 / (m : ℝ)) ^ S.card * ∑ n ∈ cut.indices ⌊X⌋₊, wt.value n| ≤ C * X ^ (1 - cm)

/-- Paper: c:ostrowski-resonance, the uniform cases of the formula. -/
theorem costr_uniform_law_holds : COstResonanceUniformLaw := by
  intro a A hb hdens P hP hP1 hlead S hS hS1 m hm j₀ r s hc hcase M hM
  obtain ⟨cm, hcm, C, hC⟩ := costr_resonance_holds a A hb hdens P hP hP1 hlead S hS hS1 m hm
    j₀ r s hc M hM
  refine ⟨cm, hcm, C, fun X hX wt cut hlo hup hmod b w => ?_⟩
  have hunif : ∀ c, Wlaw a A P S b m j₀ r s c w = (1 / (m : ℝ)) ^ S.card := by
    intro c
    rcases hcase with h1 | ⟨h2, h3⟩
    · exact cost_resonance_uniform_one a A hb P S b m j₀ r s hm h1 c w
    · exact cost_resonance_uniform_coprime a A hb P hP hP1 hlead S h2 b m j₀ r s hm hc h3 c w
  have h := hC X hX wt cut hlo hup hmod b w
  simp_rw [hunif, ← mul_sum] at h
  have hT : 0 < P.natDegree.factorial * dAlpha a A :=
    Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  rw [sum_fiberwise_of_maps_to (g := fun n => n % (P.natDegree.factorial * dAlpha a A))
    (fun n _ => mem_range.2 (Nat.mod_lt _ hT))] at h
  exact h

/-- Paper: c:ostrowski-resonance, "If `g₀ = 1`, the word law is uniform": for `(m, d_α) = 1`
the residues `z_α(V_j(n)) mod m` are jointly uniform along the five weights. -/
theorem costr_uniform_one_law (a : ℕ → ℕ) (A : ℕ) (hb : Bounded a A)
    (hdens : DensityCondition a A) (P : Polynomial ℚ) (hP : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (m : ℕ) (hm : 1 ≤ m)
    (hg : Nat.gcd m (dAlpha a A) = 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ cm : ℝ, 0 < cm ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
        cut.modulus = M → ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
        |∑ n ∈ cut.indices ⌊X⌋₊, wt.value n * ∏ j ∈ S,
              (if (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD m] then (1 : ℝ) else 0) -
          (1 / (m : ℝ)) ^ S.card * ∑ n ∈ cut.indices ⌊X⌋₊, wt.value n| ≤ C * X ^ (1 - cm) := by
  obtain ⟨-, j₀, -, r, s, hc⟩ := cost_residue_choice hb
  exact costr_uniform_law_holds a A hb hdens P hP hP1 hlead S hS hS1 m hm j₀ r s hc
    (Or.inl hg) M hM

end GelfondSarnak.PisotNumeration.COst
