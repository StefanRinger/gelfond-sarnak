import GelfondSarnak.PisotNumeration.COstSFinal
import GelfondSarnak.PisotNumeration.COstMLocal
import GelfondSarnak.PisotNumeration.CNegCharA

/-!
# Uniform Ostrowski characters: the statement and the local saving in one box

Paper, Appendix `pisot.tex`, Theorem `c:ostrowski-character` ("Uniform Ostrowski
characters"), the Ostrowski row of Table `tab:numeration-scores` of master:C (i).

## The statement

`COstCharacterStatement`: for every `α = [0; a_1, a_2, …]` with bounded partial quotients
`1 ≤ a_i ≤ A` satisfying c:ostrowski-density (`DensityCondition a A`), every integer-valued `P`
of degree `s ≥ 1` with positive leading coefficient, every finite nonempty `S ⊂ ℤ_{≥ 0}`
(a singleton if `s = 1`) and every twist degree `k`, the Ostrowski digit sum `z_α` satisfies the
character bound with the resonance integer `d_α` (`dAlpha a A`):

`|∑_{n ∈ I ∩ 𝒫} h(n) e(Q_0(n) + ∑_{j ∈ S} θ_j z_α(P(n+j) + b_j))|
  ≤ C X log^6(2X) X^{-c ‖d_α θ_{j₀}‖²}` for every `j₀ ∈ S`,

uniformly over the five weights `h ∈ {1, μ, λ, Λ, 1_prime}`, intervals `I ⊆ [1, X]`, arithmetic
progressions `𝒫`, shifts `b_j ≥ 0`, real `θ_j` and real twists `Q_0` of degree `≤ k`. This is
`CCharScoreBound (costxScore a) (dAlpha a A) P S k`, the same form as the other rows
(`PisotCharacterBound`, `CRankStatement`, `CQuadCharacterStatement`). The paper's maximum
`Θ = max_j ‖d_α θ_j‖²` is written as a bound for every `j₀ ∈ S`; the two forms are equivalent.

Conventions (as in `COstSamplingStatement`): `z_α` of an integer argument `v` is
`z_α(max(v, 0))` ("initially negative inputs are omitted"; for the arguments `P(n+j) + b_j` of
large `n` this is the paper's `z_α`).

## The local saving in one box

`costx_box_of_local`: from c:ostrowski-local (`COstLocalStatement`, proved as `costm_local`)
and an Ostrowski local representation (`COstCharLocalRep`, produced by c:ostrowski-sampling),
`|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖d_α θ_{j_*}‖²} + err)` with `Q = N^ε`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

namespace COst

open GelfondSarnak.Arithmetic

/-- Paper: c:ostrowski-character. The Ostrowski digit sum `z_α` of an integer argument as an
integer score (`z_α(max(v, 0))`). -/
def costxScore (a : ℕ → ℕ) (v : ℤ) : ℤ := (costsScore a v : ℤ)

/-- The sequence of the generic assembly for the score `z_α` is the sequence
`costsF` of the Ostrowski sampling. -/
theorem costx_cnegF_eq (a : ℕ → ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (θ : ℕ → ℝ) (Q : Polynomial ℝ) :
    cnegF (costxScore a) P S b θ Q = costsF a P S b θ Q := by
  funext n
  unfold cnegF costsF costxScore
  simp only [Int.cast_natCast]

/-- The lower factors of the Ostrowski sampling are bounded by one. -/
theorem costx_lower_bounded (ϑ : ℝ) : (costsLower ϑ).Bounded :=
  fun _ _ => (cchar_norm_eR _).le

/-- Paper: c:ostrowski-character (proof), the local saving in one box. For a fixed shape and
twist degree, c:ostrowski-local turns every Ostrowski local representation of
`Y^{-1} ∑_{y ∈ J} G(y)` into `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖d_α θ_{j_*}‖²} + err)`, with
`Q = N^ε`. -/
theorem costx_box_of_local {a : ℕ → ℕ} {A : ℕ} (hb : Bounded a A) (hdens : DensityCondition a A)
    (sh : COstLShape) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → COstCharLocalRep a sh ε N k θ en Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * costlQ ε N ^
            (-(c₄ * distZ ((dAlpha a A : ℝ) * θ (en sh.jstar)) ^ 2)) + err) := by
  obtain ⟨ε₀, hε₀, hloc'⟩ := costm_local a A hb hdens sh k
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hbd⟩ := hloc' ε hε hεε₀
  refine ⟨C, c₄, N₀, hc₄, fun N hN θ en Y G J err hY hrep => ?_⟩
  obtain ⟨data, hdata, tw, htw, f, hf, term, hterm, hclose⟩ := hrep
  have hmain : ∑ ι, data.mass ι * ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N)
        (data.datum ι).step (tw ι) (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
        (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j))))‖ ≤
      C * costlQ ε N ^ (-(c₄ * distZ ((dAlpha a A : ℝ) *
        (ccharSign sh.g₀ * θ (en sh.jstar))) ^ 2)) :=
    hbd N hN data hdata tw htw f hf
      (fun i j => costsLower (ccharSign i * θ (en j))) (fun i j => costx_lower_bounded _)
  rw [cchar_distZ_sign] at hmain
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
        (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j))))
    with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      C * costlQ ε N ^ (-(c₄ * distZ ((dAlpha a A : ℝ) * θ (en sh.jstar)) ^ 2)) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

/-- One box: the local saving `C_j Q^{-c_4 Θ}` at `Q = N^ε`, `N = Y^ζ`, is at most
`C Y^{-sΘ}` once `s ≤ ζ ε c` for a lower bound `c ≤ c_4`. -/
theorem costx_box_convert {ε Y ζ Cj c₄ cl Θ s Cl : ℝ} (hY : 1 ≤ Y) (hζ : 0 ≤ ζ) (hε : 0 ≤ ε)
    (hclc : cl ≤ c₄) (hCj : Cj ≤ Cl) (hCl : 0 ≤ Cl) (hΘ0 : 0 ≤ Θ) (hs : s ≤ ζ * ε * cl) :
    Cj * costlQ ε (Y ^ ζ) ^ (-(c₄ * Θ)) ≤ Cl * Y ^ (-(s * Θ)) := by
  have hY0 : 0 ≤ Y := by linarith
  have hQ : costlQ ε (Y ^ ζ) ^ (-(c₄ * Θ)) = Y ^ (-(ζ * ε * c₄ * Θ)) := by
    unfold costlQ
    rw [← Real.rpow_mul hY0, ← Real.rpow_mul hY0]
    congr 1; ring
  rw [hQ]
  have hle : s * Θ ≤ ζ * ε * c₄ * Θ := by
    have h1 : ζ * ε * cl ≤ ζ * ε * c₄ := mul_le_mul_of_nonneg_left hclc (mul_nonneg hζ hε)
    exact mul_le_mul_of_nonneg_right (hs.trans h1) hΘ0
  have h2 : Y ^ (-(ζ * ε * c₄ * Θ)) ≤ Y ^ (-(s * Θ)) := cchar_rpow_neg_mono hY hle
  have h3 : 0 ≤ Y ^ (-(ζ * ε * c₄ * Θ)) := Real.rpow_nonneg hY0 _
  calc Cj * Y ^ (-(ζ * ε * c₄ * Θ)) ≤ Cl * Y ^ (-(ζ * ε * c₄ * Θ)) :=
        mul_le_mul_of_nonneg_right hCj h3
    _ ≤ Cl * Y ^ (-(s * Θ)) := mul_le_mul_of_nonneg_left h2 hCl

end COst

open COst

/-- Paper: c:ostrowski-character (Theorem "Uniform Ostrowski characters"), the Ostrowski row of
Table tab:numeration-scores of master:C (i). For every `α = [0; a_1, a_2, …]` with bounded
partial quotients `1 ≤ a_i ≤ A` satisfying c:ostrowski-density, every integer-valued `P` of
degree `s ≥ 1` with positive leading coefficient, every finite nonempty `S` (a singleton if
`s = 1`) and every twist degree `k`, the Ostrowski digit sum `z_α` satisfies
eq:main-pisot-character with `D_z = d_α`, uniformly over the five weights, intervals
`I ⊆ [1, X]`, progressions, shifts `b_j ≥ 0`, real `θ_j` and real twists of degree `≤ k`. -/
def COstCharacterStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (costxScore a) (dAlpha a A) P S k

end GelfondSarnak.PisotNumeration
