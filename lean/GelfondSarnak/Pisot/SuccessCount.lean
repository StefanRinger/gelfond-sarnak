import GelfondSarnak.Pisot.Trials

/-!
# Success counts at moving centers (Appendix E, proof of Proposition `d:pisot-integer-change`)

"At each center apply Lemma `d:pisot-trial` ... The selected box depends only on the shifts and
center, and its volume is bounded below by a fixed `c₀ > 0`. These tests have individual and
pairwise Haar limits uniformly in the shifts."

`trials_count_le_shift` is `trials_count_le` with an arbitrary box centre in every row (the box
selected at each center may depend on the shifts and the center): the proportion of `n < N` for
which `x = an + b` misses the selected box at every one of `T` separated levels is at most
`η + Cβ^{H}/N` for levels at most `H`, uniformly in `b` and in the centres.

`many_successes`: grouping `s·T` separated centers into `s` groups of `T`, outside at most
`s(ηN + Cβ^H)` inputs every group contains a hit, so at least `s` centers succeed. This replaces
the paper's second-moment count ("mean at least `c₀m − o(1)`, variance at most `m + o(1)`") by the
union bound over groups; both give a number of successes tending to infinity outside a
proportion tending to zero.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper, Appendix C, Lemma `c:separated-trials` with row-dependent boxes (as used in the proof
of Proposition `d:pisot-integer-change`): for levels `h_1 < ⋯ < h_T` above `H₀` with gaps `≥ g₀`
and at most `H`, the number of `n < N` for which `x = an + b` fails the test
`dZ(p_{h_i}(x)_j + c_{ij}) < ε` in some coordinate at every level is at most `ηN + Cβ^H`,
uniformly in `b` and in the box centres `−c`. -/
theorem trials_count_le_shift (hβ : 1 < β) {a : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (T g0 H0 : ℕ) (C : ℝ), ∀ lev : Fin T → ℕ, (∀ i j, i < j → lev i + g0 ≤ lev j) →
      (∀ i, H0 ≤ lev i) → ∀ Hmax : ℕ, (∀ i, lev i ≤ Hmax) → ∀ (N : ℕ) (b : ℝ)
        (c : Fin T × Fin (dimP β) → ℝ),
        (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j + c (i, j))).card : ℝ) ≤
          η * N + C * β ^ Hmax := by
  have hβ0 : 0 < β := by linarith
  set q : ℝ := (ε / 2) ^ dimP β with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show 1 - q < 1 by linarith)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((T : ℝ) * dimP β) / (4 * ρ ^ 2))
  obtain ⟨g0, H0, c0, hc0, hfr⟩ := trials_freq (β := β) hβ ha K T
  refine ⟨T, g0, H0, 2 * ((Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
    (1 / (2 * c0))), fun lev hgap hH Hmax hHmax N b c => ?_⟩
  set θ := thetaT β a lev with hθ
  set G : ℕ := max (K + 1) (⌈4 / ε⌉₊ + 1) with hG
  have hKG : K < G := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hG0 : 0 < G := by omega
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG0
  have hGε : 4 / ε ≤ G := by
    have h1 : (⌈4 / ε⌉₊ : ℝ) ≤ G := by exact_mod_cast (le_max_right _ _).trans' (Nat.le_succ _)
    exact (Nat.le_ceil _).trans h1
  have hbound : ∀ (ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) x,
      |freqF ι x| ≤ (K : ℤ) := by
    intro ι x
    unfold freqF
    have h1 := (ι x).1.isLt
    have h2 := (ι x).2.isLt
    rw [abs_le]
    constructor <;> omega
  have hres : ∀ ι : Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1 := by
    intro ι hι h1
    have hpos := hfr lev hgap hH Hmax hHmax _ (hbound ι) hι
    rw [ePhase_eq_one_iff] at h1
    obtain ⟨z, hz⟩ := h1
    rw [hz, dZ_intCast] at hpos
    have : 0 < c0 / β ^ Hmax := by positivity
    linarith
  have hCres : Cres K θ ≤ (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
      (1 / (2 * (c0 / β ^ Hmax))) := by
    exact Cres_le K θ (by positivity) fun ι hι => hfr lev hgap hH Hmax hHmax _ (hbound ι) hι
  set E : Set (Fin T × Fin (dimP β) → ℝ) := {y | ∀ i, ∃ j, ε ≤ dZ (y (i, j) - 0)} with hE
  set γ : Fin T × Fin (dimP β) → ℝ := fun x => -(b / β ^ lev x.1) * eta β x.2 + c x with hγ
  have hvis := visits_le hKG hρ0 θ hres E γ N
  have hfilt : (range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E) =
      (range N).filter (fun n : ℕ =>
        ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j + c (i, j))) := by
    refine Finset.filter_congr fun n _ => ?_
    have e : ∀ i j, (n : ℝ) * (-(a / β ^ lev i) * eta β j) + (-(b / β ^ lev i) * eta β j + c (i, j))
        - 0 = -((a * n + b) / β ^ lev i) * eta β j + c (i, j) := by
      intro i j; ring
    simp only [hE, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ, hγ, thetaT, e]
  -- the grid majorant
  have hq1 : 0 ≤ 2 * (ε - ρ) - 2 / G := by
    have : 2 / (G : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hGr]
      have := mul_le_mul_of_nonneg_left hGε hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at this
      linarith
    rw [hρ]; linarith
  have hgrid := grid_fail_le hG0 (fun _ => (0 : ℝ)) (show 0 < ε - ρ by rw [hρ]; linarith)
    (show 2 * (ε - ρ) ≤ 1 by rw [hρ]; linarith) hq1 E (fun e he => he)
  have hqq : 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β ≤ 1 - q := by
    have : ε / 2 ≤ 2 * (ε - ρ) - 2 / G := by
      have : 2 / (G : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hGr]
        have := mul_le_mul_of_nonneg_left hGε hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at this
        linarith
      rw [hρ]; linarith
    have := pow_le_pow_left₀ (by positivity) this (dimP β)
    linarith
  have hq1' : 0 ≤ 1 - (2 * (ε - ρ) - 2 / G) ^ dimP β := by
    have : 2 * (ε - ρ) - 2 / G ≤ 1 := by
      have : 0 ≤ 2 / (G : ℝ) := by positivity
      rw [hρ]; linarith
    have := pow_le_one₀ hq1 this (n := dimP β)
    linarith
  have hfrac : (((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        fun c => ∃ e ∈ E, Near ρ e (gridPt G c)).card : ℝ) /
      (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β)) ≤ η / 4 :=
    hgrid.trans ((pow_le_pow_left₀ hq1' hqq T).trans hT.le)
  -- the smoothing loss
  have hτ : (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2) ≤ 1 / 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK
    push_cast
    nlinarith
  set cnt : ℝ := (((range N).filter fun n : ℕ =>
          ∀ i, ∃ j, ε ≤ dZ (-((a * n + b) / β ^ lev i) * eta β j + c (i, j))).card : ℝ) with hcnt
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hCres' : Cres K θ ≤ (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
      (1 / (2 * c0)) * β ^ Hmax := by
    have e : (Fintype.card (Fin T × Fin (dimP β) → Fin (K + 1) × Fin (K + 1)) : ℝ) *
        (1 / (2 * (c0 / β ^ Hmax))) = (Fintype.card (Fin T × Fin (dimP β) →
          Fin (K + 1) × Fin (K + 1)) : ℝ) * (1 / (2 * c0)) * β ^ Hmax := by
      field_simp
    exact hCres.trans_eq e
  have hNfrac := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg N)
  have hvis' : (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt ≤
      N * ((((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) /
          (G : ℝ) ^ Fintype.card (Fin T × Fin (dimP β))) + Cres K θ := by
    rw [hcnt, ← hfilt]
    convert hvis using 4
    ext n
    simp only [Finset.mem_filter]
  have hloss : cnt / 2 ≤ (1 - (Fintype.card (Fin T × Fin (dimP β)) : ℝ) / (4 * (K + 1) * ρ ^ 2)) * cnt := by
    nlinarith
  have hηN : 0 ≤ η * N := by positivity
  have e1 : (N : ℝ) * (η / 4) = η * N / 4 := by ring
  linarith



open Classical in
/-- Grouped trials (proof of Proposition `d:pisot-integer-change`, success count): for `s` groups
of `T` separated levels, the number of `n < N` for which some group misses its selected boxes at
all its levels is at most `s(ηN + Cβ^H)`, uniformly in `b` and the box centres. Outside this set
every group contains a hit. -/
theorem many_successes (hβ : 1 < β) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ (T g0 H0 : ℕ) (C : ℝ), ∀ (s : ℕ) (lev : Fin s → Fin T → ℕ),
      (∀ g, ∀ i j, i < j → lev g i + g0 ≤ lev g j) → (∀ g i, H0 ≤ lev g i) → ∀ Hmax : ℕ,
      (∀ g i, lev g i ≤ Hmax) → ∀ (N : ℕ) (b : ℝ) (c : Fin s → Fin T × Fin (dimP β) → ℝ),
        (((range N).filter fun n : ℕ => ∃ g, ∀ i, ∃ j,
          ε ≤ dZ (-((a * n + b) / β ^ lev g i) * eta β j + c g (i, j))).card : ℝ) ≤
          s * (η * N + C * β ^ Hmax) := by
  obtain ⟨T, g0, H0, C, hT⟩ := trials_count_le_shift (β := β) hβ ha hε hε1 hη
  refine ⟨T, g0, H0, C, fun s lev hgap hH Hmax hHmax N b c => ?_⟩
  have hsub : ((range N).filter fun n : ℕ => ∃ g, ∀ i, ∃ j,
      ε ≤ dZ (-((a * n + b) / β ^ lev g i) * eta β j + c g (i, j))) ⊆
      (univ : Finset (Fin s)).biUnion fun g => (range N).filter fun n : ℕ => ∀ i, ∃ j,
        ε ≤ dZ (-((a * n + b) / β ^ lev g i) * eta β j + c g (i, j)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnr, g, hg⟩ := hn
    exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, Finset.mem_filter.2 ⟨hnr, hg⟩⟩
  calc _ ≤ (((univ : Finset (Fin s)).biUnion fun g => (range N).filter fun n : ℕ => ∀ i, ∃ j,
        ε ≤ dZ (-((a * n + b) / β ^ lev g i) * eta β j + c g (i, j))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ g : Fin s, ((((range N).filter fun n : ℕ => ∀ i, ∃ j,
        ε ≤ dZ (-((a * n + b) / β ^ lev g i) * eta β j + c g (i, j))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g : Fin s, (η * N + C * β ^ Hmax) :=
        Finset.sum_le_sum fun g _ => hT (lev g) (hgap g) (hH g) Hmax (hHmax g) N b (c g)
    _ = s * (η * N + C * β ^ Hmax) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end GelfondSarnak.Pisot
