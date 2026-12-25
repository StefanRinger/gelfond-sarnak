import GelfondSarnak.Pisot.TrialCase

/-!
# The displacements of the second word (Appendix E, proof of Lemma `d:pisot-trial`)

"The second word moves by `q/p` times the first-word change: by `q β^{b+P_e} u_e` for the
`a`-slot, where `A_e = p u_e`, and by `q β^{b+P_e} Δ_e ∑_{i<n} β^{iΛ_e} / p` for the `τ`-slot."

* `Design.sA`, `Design.sT`, `Design.dK`: the two displacements and the class elements.
* `Design.dK_spec`: integrality, the first- and second-word value changes and additivity.
* `ResetData.isLattice_of`, `ResetData.isTiny_of`: verification of the cut conditions.
* `geom_pow_le`, `norm_emb_geom_le`: bounds for the copy sums.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem isIntegral_of_coe_mem {x : Fld β} (hx : ((x : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) :
    IsIntegral ℤ x := by
  obtain ⟨y, hy, hyx⟩ := exists_fld_of_adjoin hx
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

omit [Fact (IsIntegral ℤ β)] in
theorem coe_valK (w : List (Dig β)) : ((PisotFrame.valK (β := β) w : Fld β) : ℝ) = valLF β w :=
  PisotFrame.coe_valK w

theorem isIntegral_valK (w : List (Dig β)) : IsIntegral ℤ (PisotFrame.valK (β := β) w) :=
  isIntegral_hornerK _

namespace ResetData

variable {ω : List ℕ} (D : ResetData β ω)

/-- A displacement whose quotient is an element of `ℤ[β]` with small conjugates is a lattice
displacement. -/
theorem isLattice_of {E : ℝ} (hE : ∀ (lam : Fld β),
    ((lam : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) → ∀ ε' : ℝ, 0 ≤ ε' →
    (∀ σ : Emb β, σ ≠ realEmb β → ‖σ lam‖ ≤ ε') →
    ∃ c' : Fin (dimP β) → ℤ, ((lam : Fld β) : ℝ) = ∑ k, (c' k : ℝ) * β ^ (k : ℕ) ∧
      ∀ j, |physPoint β (lam : ℝ) j - c' j| ≤ E * ε')
    {h : ℕ} {s : ℝ} (lam : Fld β) (hs : s / β ^ h = (lam : ℝ))
    (hmem : ((lam : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hconj : ∀ σ : Emb β, σ ≠ realEmb β → ‖σ lam‖ ≤ ε') (hsmall : E * ε' < D.ε / 8) :
    D.IsLattice h s := by
  obtain ⟨c', hc', hd⟩ := hE lam hmem ε' hε' hconj
  exact ⟨c', by rw [hs, hc'], fun j => by rw [hs]; exact (hd j).trans_lt hsmall⟩

/-- A displacement whose quotient is small is tiny. -/
theorem isTiny_of {E : ℝ} (hE : ∀ (t : ℝ) (k : Fin (dimP β)), |physPoint β t k| ≤ E * |t|)
    {h : ℕ} {s : ℝ} (hs0 : 0 ≤ s / β ^ h) (hsm : E * (s / β ^ h) < D.ε / 8) :
    D.IsTiny h s := fun j => by
  refine (hE _ j).trans_lt ?_
  rw [abs_of_nonneg hs0]; exact hsm

end ResetData

omit [Fact (IsIntegral ℤ β)] in
/-- `∑_{i<n} β^{iΛ} ≤ β^{(n−1)Λ} β/(β − 1)` for `Λ ≥ 1`. -/
theorem geom_pow_le (hβ : 1 < β) {Λ : ℕ} (hΛ : 1 ≤ Λ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), β ^ (i * Λ) ≤ β ^ (n * Λ) * (β / (β - 1)) := by
  have hβ1 : 0 < β - 1 := by linarith
  have hβ0 : 0 < β := by linarith
  induction n with
  | zero => simp; rw [le_div_iff₀ hβ1]; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : β ^ (n * Λ) * β ≤ β ^ ((n + 1) * Λ) := by
      rw [show (n + 1) * Λ = n * Λ + Λ by ring, pow_add]
      exact mul_le_mul_of_nonneg_left (by
        calc β = β ^ 1 := (pow_one β).symm
          _ ≤ β ^ Λ := pow_le_pow_right₀ hβ.le hΛ) (by positivity)
    have h2 : β ^ (n * Λ) * (β / (β - 1)) = β ^ (n * Λ) * β / (β - 1) := by ring
    have h3 : β ^ (n * Λ) * β / (β - 1) ≤ β ^ ((n + 1) * Λ) / (β - 1) :=
      div_le_div_of_nonneg_right h1 hβ1.le
    have h4 : β ^ ((n + 1) * Λ) / (β - 1) + β ^ ((n + 1) * Λ) =
        β ^ ((n + 1) * Λ) * (β / (β - 1)) := by field_simp; ring
    linarith

omit [Fact (IsIntegral ℤ β)] in
/-- The conjugates of `∑_{i<n} β^{iΛ}` are at most `n`. -/
theorem norm_emb_geom_le (hP : IsPisot β) (σ : Emb β) (hσ : σ ≠ realEmb β) (Λ n : ℕ) :
    ‖σ (∑ i ∈ Finset.range n, gen β ^ (i * Λ))‖ ≤ n := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖σ (gen β ^ (i * Λ))‖ ≤ 1 := by
    intro i _
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ hσ).le
  refine (Finset.sum_le_sum this).trans ?_
  simp

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

namespace Design

variable {Fr : PisotFrame (lowFirst M) β} (X : Design Fr)

/-- The copy sum `∑_{i<nr+1} β^{iΛ_e}`. -/
def gsum (e : ℕ) : ℝ := ∑ i ∈ Finset.range (X.nr + 1), β ^ (i * X.Λ e)

/-- The `a`-displacement `q β^{b+P_e} u_e`. -/
def sA (L b q : ℕ) (u : ℕ → ℝ) (e : ℕ) : ℝ := q * β ^ (b + X.slot L e) * u e

/-- The `τ`-displacement `q β^{b+P_e} Δ_e (∑_{i<n} β^{iΛ_e})/p`. -/
def sT (L b p q : ℕ) (e : ℕ) : ℝ :=
  q * β ^ (b + X.slot L e) * (valLF β (X.Y e false true) - valLF β (X.Y e false false)) *
    (X.gsum e / p)

/-- The class elements `[a] β^{P_e} u_e + [τ] β^{P_e} Δ_e w_e`. -/
def dK (L : ℕ) (uK wK : ℕ → Fld β) (e : ℕ) (a τ : Bool) : Fld β :=
  (if a then gen β ^ X.slot L e * uK e else 0) +
    (if τ then gen β ^ X.slot L e * (PisotFrame.valK (X.Y e false true) -
      PisotFrame.valK (X.Y e false false)) * wK e else 0)

omit [Fact (IsIntegral ℤ β)] in
theorem gsum_eq (e : ℕ) : X.gsum e = 1 + ∑ i ∈ Finset.range X.nr, β ^ ((i + 1) * X.Λ e) := by
  unfold gsum
  rw [Finset.sum_range_succ', zero_mul, pow_zero, add_comm]

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: the class elements are integral, give
the first-word changes `p δ` and the second-word displacements `q β^b δ`, and the first-word
values are additive. -/
theorem dK_spec {L R b p q : ℕ} (hp : 0 < p) (u : ℕ → ℝ) (uK wK : ℕ → Fld β)
    (huK : ∀ e, (uK e : ℝ) = u e) (huKi : ∀ e, IsIntegral ℤ (uK e))
    (hwK : ∀ e, (p : ℝ) * (wK e : ℝ) = X.gsum e) (hwKi : ∀ e, IsIntegral ℤ (wK e))
    (hτc : ∀ e, e < X.nc → valLF β (X.Y e true true) - valLF β (X.Y e true false) =
      valLF β (X.Y e false true) - valLF β (X.Y e false false))
    (hac : ∀ e, e < X.nc → valLF β (X.Y e true false) - valLF β (X.Y e false false) = p * u e) :
    (∀ e a τ, IsIntegral ℤ (X.dK L uK wK e a τ)) ∧
      (∀ e, e < X.nc → ∀ a τ, valLF β (X.word L R (varSel e a τ)) -
        valLF β (X.word L R baseSel) = p * (X.dK L uK wK e a τ : ℝ)) ∧
      (∀ e a τ, shiftAt (X.sA L b q u e) (X.sT L b p q e) a τ =
        q * β ^ b * (X.dK L uK wK e a τ : ℝ)) ∧
      ∀ e, e < X.nc → valLF β (X.word L R (varSel e true true)) +
        valLF β (X.word L R baseSel) = valLF β (X.word L R (varSel e true false)) +
          valLF β (X.word L R (varSel e false true)) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hgen := isIntegral_gen (β := β)
  have hΔ : ∀ e, ((PisotFrame.valK (X.Y e false true) - PisotFrame.valK (X.Y e false false) :
      Fld β) : ℝ) = valLF β (X.Y e false true) - valLF β (X.Y e false false) := by
    intro e; push_cast; rw [coe_valK, coe_valK]
  have hsub := fun e (he : e < X.nc) a τ => X.val_word_sub he L R a τ
  refine ⟨fun e a τ => ?_, fun e he a τ => ?_, fun e a τ => ?_, fun e he => ?_⟩
  · unfold dK
    refine IsIntegral.add ?_ ?_
    · split_ifs
      · exact (hgen.pow _).mul (huKi e)
      · exact isIntegral_zero
    · split_ifs
      · exact ((hgen.pow _).mul ((isIntegral_valK _).sub (isIntegral_valK _))).mul (hwKi e)
      · exact isIntegral_zero
  · rw [hsub e he a τ]
    have hg := X.gsum_eq e
    unfold dK
    cases a <;> cases τ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] <;>
      push_cast [coe_gen, hΔ, huK]
    · ring
    · have hw := hwK e
      rw [hg] at hw
      linear_combination (-(β ^ X.slot L e *
        (valLF β (X.Y e false true) - valLF β (X.Y e false false)))) * hw
    · rw [hac e he]; ring
    · have hw := hwK e
      rw [hg] at hw
      have h1 := hτc e he
      have h2 := hac e he
      linear_combination β ^ X.slot L e * h1 + β ^ X.slot L e * h2 - β ^ X.slot L e *
        (valLF β (X.Y e false true) - valLF β (X.Y e false false)) * hw
  · unfold shiftAt sA sT dK
    cases a <;> cases τ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] <;>
      push_cast [coe_gen, hΔ, huK]
    · ring
    · rw [← hwK e]; field_simp; ring
    · ring
    · rw [← hwK e]; field_simp; ring
  · have h11 := hsub e he true true
    have h10 := hsub e he true false
    have h01 := hsub e he false true
    have h1 := hτc e he
    linear_combination h11 - h10 - h01 + β ^ X.slot L e * h1

end Design

end

end GelfondSarnak.Pisot
