import GelfondSarnak.PisotNumeration.CSmp2MStage

/-!
# `c:row-independence`, Type II, the stage in `y`

Paper, proof of Proposition `c:arithmetic-sampling`, "Independence of the finite polynomial
rows", Type II after the multiplier stage: "For a highest occupied degree `r > 0`, test in `y`
… The resulting arrays are within `N^{K_0^4}` …, so their leading distances are at least
`N^{−K_0^6}`. … The interval length `Y ≥ N^{K_0^{11}}` gives means … and discrepancy ….
A union over `(3N^{K_0^2})^{2(d−1)(s+1)^2}` arrays proves `c:row-independence`."

The Type II rows `α_c m_i^l y^ρ` (`CSampRowIdx 2 r s [1, s]`) with `ρ ≥ 1` are row
coordinates on the values `α_c m_i^l` (`csmp2Val`, `l = j + 1`), with order `ρ`
(`csmp2YData`); the rows with `ρ = 0` are constants, which are exactly the values
`α_c m_i^l` themselves (`csmp2_split`). So, for fixed multipliers whose values pass the row
tests at two levels (`N^{−a₁}` through `N^{X}`, and `N^{−K⁴}` through `N^{K²}`), the argument of
Type I applies verbatim (`csmp2_ystage`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

variable {r s : ℕ}

/-- The Type II rows. -/
abbrev CSmp2TII (r s : ℕ) : Type := CSampRowIdx 2 r s (Finset.Icc 1 s)

theorem csmp2_rowIdx_ext {g r s : ℕ} {lset : Finset ℕ} {R R' : CSampRowIdx g r s lset}
    (h1 : R.grp = R'.grp) (h2 : R.coord = R'.coord) (h3 : R.pw = R'.pw) (h4 : R.deg = R'.deg) :
    R = R' :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext (Fin.ext h3) (Fin.ext h4))))

/-- The value label `(i, c, l − 1)` of a row. -/
def csmp2Lab (R : CSmp2TII r s) : Fin 2 × Fin r × Fin s :=
  (R.grp, R.coord, ⟨R.pw - 1, by have := R.deg_lt_pw; have := R.pw_le; omega⟩)

theorem csmp2_value_lab (α : Fin r → ℝ) (mm : Fin 2 → ℤ) (R : CSmp2TII r s) (y : ℝ) :
    csampRowValue α mm R y = csmp2Val s α mm (csmp2Lab R) * y ^ R.deg := by
  unfold csampRowValue csmp2Val csmp2Lab
  have h1 : R.pw - 1 + 1 = R.pw := by have := R.deg_lt_pw; omega
  simp only [h1]

/-- The nonconstant Type II rows. -/
abbrev CSmp2TIIn (r s : ℕ) : Type := {R : CSmp2TII r s // 1 ≤ R.deg}

/-- The nonconstant Type II rows as row coordinates on the values `α_c m_i^l`. -/
def csmp2YData (r s : ℕ) : RowCoordinates (CSmp2TIIn r s) (Fin 2 × Fin r × Fin s) where
  row := fun R => csmp2Lab R.1
  order := fun R => R.1.deg
  order_pos := fun R => R.2
  distinct := fun R R' h => by
    simp only [csmp2Lab, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    have := R.1.deg_lt_pw; have := R'.1.deg_lt_pw
    exact Subtype.ext (csmp2_rowIdx_ext h1 h2 (by omega) h4)
  multiplier := fun _ => 1
  multiplier_pos := fun _ => le_rfl

/-- The constant row `(i, c, j + 1, 0)` of a value label. -/
def csmp2Row0 (x : Fin 2 × Fin r × Fin s) : CSmp2TII r s :=
  ⟨(x.1, x.2.1, ⟨(x.2.2 : ℕ) + 1, by omega⟩, ⟨0, by omega⟩),
    Finset.mem_Icc.mpr ⟨by simp, by simp⟩, by simp⟩

theorem csmp2_row0_lab (R : CSmp2TII r s) (hR : ¬ 1 ≤ R.deg) : csmp2Row0 (csmp2Lab R) = R := by
  refine csmp2_rowIdx_ext rfl rfl ?_ ?_
  · change R.pw - 1 + 1 = R.pw
    have := R.deg_lt_pw; omega
  · change 0 = R.deg; omega

/-- The constant/nonconstant split of an array on the Type II rows. -/
theorem csmp2_split (α : Fin r → ℝ) (mm : Fin 2 → ℤ) (f : CSmp2TII r s → ℤ) (y : ℝ) :
    ∑ R, (f R : ℝ) * csampRowValue α mm R y =
      (∑ R : CSmp2TIIn r s, ((fun R : CSmp2TIIn r s => f R.1) R : ℝ) *
          csmp2Val s α mm ((csmp2YData r s).row R) * y ^ (csmp2YData r s).order R) +
        ∑ x, (f (csmp2Row0 x) : ℝ) * csmp2Val s α mm x := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun R : CSmp2TII r s => 1 ≤ R.deg)]
  congr 1
  · refine Finset.sum_congr rfl fun R _ => ?_
    rw [csmp2_value_lab]; simp only [csmp2YData]; ring
  · let eqv : {R : CSmp2TII r s // ¬ 1 ≤ R.deg} ≃ Fin 2 × Fin r × Fin s :=
      { toFun := fun R => csmp2Lab R.1
        invFun := fun x => ⟨csmp2Row0 x, by simp [csmp2Row0, CSampRowIdx.deg]⟩
        left_inv := fun R => Subtype.ext (csmp2_row0_lab R.1 R.2)
        right_inv := fun x => by
          obtain ⟨i, c, j⟩ := x
          simp [csmp2Lab, csmp2Row0, CSampRowIdx.grp, CSampRowIdx.coord, CSampRowIdx.pw] }
    refine Fintype.sum_equiv eqv _ _ fun R => ?_
    change (f R.1 : ℝ) * csampRowValue α mm R.1 y =
      (f (csmp2Row0 (csmp2Lab R.1)) : ℝ) * csmp2Val s α mm (csmp2Lab R.1)
    rw [csmp2_row0_lab R.1 R.2, csmp2_value_lab]
    have : R.1.deg = 0 := by have := R.2; omega
    rw [this, pow_zero, mul_one]

/-- The coefficient exponent `X = (K⁴ 2^s + 1)s + 2K⁴ + K² + 1` of the `y` stage. -/
def csmp2YX (s K : ℕ) : ℝ := ((K : ℝ) ^ 4 * 2 ^ s + 1) * s + 2 * (K : ℝ) ^ 4 + (K : ℝ) ^ 2 + 1

open Classical in
/-- Paper: c:row-independence, Type II, the `y` stage: for fixed multipliers whose values
`α_c m_i^l` pass the row tests `N^{−a₁}` through `N^X` and `N^{−K⁴}` through `N^{K²}`, all but
`L N^{−10K}` of the `y` in an interval of length `L ≥ N^{K^{11}}` satisfy the inequality of
`c:row-independence`. Here `a₁ + K⁴2^s < K^{11}` and `2K⁴ 2^s + 2 ≤ K^{11}`, and
`2r(s+1)² K² − K⁴ < −10K`. -/
theorem csmp2_ystage (r s K : ℕ) (hs : 1 ≤ s) {a₁ : ℝ}
    (h1 : a₁ + (K : ℝ) ^ 4 * 2 ^ s < (K : ℝ) ^ 11)
    (h2 : 2 * ((K : ℝ) ^ 4 * 2 ^ s) + 2 ≤ (K : ℝ) ^ 11)
    (h3 : (K : ℝ) ^ 2 * ((2 * r * (s + 1) ^ 2 : ℕ) : ℝ) - (K : ℝ) ^ 4 < -(10 * (K : ℝ)))
    (hK1 : 1 ≤ K) (α : Fin r → ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ mm : Fin 2 → ℤ,
      RowNonresonance (csmp2Val s α mm) (N ^ csmp2YX s K) (N ^ (-a₁)) →
      RowNonresonance (csmp2Val s α mm) (N ^ ((K : ℝ) ^ 2)) (N ^ (-((K : ℝ) ^ 4))) →
      ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
        (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep 2 r s (Finset.Icc 1 s) α mm N K ((A₀ + n : ℤ) : ℝ))).card : ℝ) ≤
          L * N ^ (-(10 * (K : ℝ))) := by
  set Kr : ℝ := (K : ℝ) with hKr
  have hK0 : (0 : ℝ) < Kr := by rw [hKr]; exact_mod_cast hK1
  have hK4 : 0 < Kr ^ 4 := by positivity
  set nB : ℕ := 2 * r * (s + 1) ^ 2 with hnB
  obtain ⟨N₁, hN₁⟩ := csmp2_count_array (csmp2YData r s) (fun _ => rfl) hs
    (fun R => by
      change R.1.deg ≤ s
      have := R.1.deg_lt_pw; have := R.1.pw_le; omega) hK4
  have ev := (eventually_ge_atTop N₁).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le (3 / 2) (p := a₁ - Kr ^ 11) (q := -(Kr ^ 4 * 2 ^ s)) (by linarith)).and <|
    (csamp_ev_mul_le (10 * 3 ^ nB) h3)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN mm hT1 hT0 L hL A₀ => ?_⟩
  obtain ⟨hNa, hN1, e1, e2⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hLpos' : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hgap : 0 < N ^ (-a₁) := by positivity
  have hlin3 : 1 / (2 * (L : ℝ) * N ^ (-a₁)) ≤ N ^ (-(Kr ^ 4 * 2 ^ s)) / 3 := by
    have hNK : 0 < N ^ (Kr ^ 11) := by positivity
    calc 1 / (2 * (L : ℝ) * N ^ (-a₁)) = N ^ a₁ / (2 * L) := by
          rw [Real.rpow_neg hN0.le]; field_simp
      _ ≤ N ^ a₁ / (2 * N ^ (Kr ^ 11)) := by gcongr
      _ = 3 / 2 * N ^ (a₁ - Kr ^ 11) / 3 := by rw [Real.rpow_sub hN0]; field_simp
      _ ≤ N ^ (-(Kr ^ 4 * 2 ^ s)) / 3 := by linarith
  have hL2 : N ^ (2 * (Kr ^ 4 * 2 ^ s) + 2) ≤ (L : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1 h2) hL
  have hcount := hN₁ N hNa (Kr ^ 2) (by positivity) (csmp2Val s α mm) _ hgap L hL2 hlin3
    (by unfold csmp2YX at hT1; exact hT1)
  set err : ℝ := N ^ (-(Kr ^ 4)) with herr
  have hFb1 : 1 ≤ N ^ (Kr ^ 2) := Real.one_le_rpow hN1 (by positivity)
  -- one array
  have hper : ∀ f : CSmp2TII r s → ℤ, f ≠ 0 → (∀ R, |(f R : ℝ)| ≤ N ^ (Kr ^ 2)) →
      (((Finset.range L).filter (fun n : ℕ =>
        circleNorm (∑ R, (f R : ℝ) * csampRowValue α mm R ((A₀ + n : ℤ) : ℝ)) < err)).card : ℝ)
        ≤ 10 * L * err := by
    intro f hf hfb
    simp_rw [csmp2_split α mm f]
    by_cases hz : (fun R : CSmp2TIIn r s => f R.1) = 0
    · have hempty : (Finset.range L).filter (fun n : ℕ =>
          circleNorm ((∑ R : CSmp2TIIn r s, ((fun R : CSmp2TIIn r s => f R.1) R : ℝ) *
            csmp2Val s α mm ((csmp2YData r s).row R) *
              ((A₀ + n : ℤ) : ℝ) ^ (csmp2YData r s).order R) +
            ∑ x, (f (csmp2Row0 x) : ℝ) * csmp2Val s α mm x) < err) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _
        rw [hz]
        simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
          not_lt]
        have hg : (fun x => f (csmp2Row0 x)) ≠ 0 := by
          intro h0
          apply hf
          funext R
          by_cases hR : 1 ≤ R.deg
          · exact congrFun hz ⟨R, hR⟩
          · have := congrFun h0 (csmp2Lab R)
            simp only [csmp2_row0_lab R hR] at this
            exact this
        exact hT0 _ hg (fun x => hfb _)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · exact hcount _ hz (fun R => hfb R.1) A₀ _
  -- the union over arrays
  obtain ⟨hin, hcard, hbd⟩ := csmp2_box_facts (CSmp2TII r s) hFb1
  set box := Fintype.piFinset (fun _ : CSmp2TII r s =>
    Finset.Icc (-(⌊N ^ (Kr ^ 2)⌋₊ : ℤ)) ⌊N ^ (Kr ^ 2)⌋₊)
  have hsub : (Finset.range L).filter (fun n : ℕ =>
      ¬ CSampRowIndep 2 r s (Finset.Icc 1 s) α mm N K ((A₀ + n : ℤ) : ℝ)) ⊆
      (box.filter (fun f => f ≠ 0)).biUnion (fun f => (Finset.range L).filter (fun n : ℕ =>
        circleNorm (∑ R, (f R : ℝ) * csampRowValue α mm R ((A₀ + n : ℤ) : ℝ)) < err)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnL, hbad⟩ := hn
    unfold CSampRowIndep RowNonresonance at hbad
    push Not at hbad
    obtain ⟨f, hf0, hfb, hlt⟩ := hbad
    rw [Finset.mem_biUnion]
    exact ⟨f, Finset.mem_filter.mpr ⟨hin f hfb, hf0⟩, Finset.mem_filter.mpr ⟨hnL, hlt⟩⟩
  have hnR : Fintype.card (CSmp2TII r s) ≤ nB := csamp_card_rows_le
  have hcard' : (box.card : ℝ) ≤ 3 ^ nB * N ^ (Kr ^ 2 * nB) := by
    calc (box.card : ℝ) ≤ (3 * N ^ (Kr ^ 2)) ^ Fintype.card (CSmp2TII r s) := hcard
      _ ≤ (3 * N ^ (Kr ^ 2)) ^ nB := pow_le_pow_right₀ (by linarith) hnR
      _ = 3 ^ nB * N ^ (Kr ^ 2 * nB) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (Kr ^ 2)), ← Real.rpow_mul hN0.le]
  have hcnt := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep 2 r s (Finset.Icc 1 s) α mm N K ((A₀ + n : ℤ) : ℝ))).card : ℝ)
      ≤ ∑ f ∈ box.filter (fun f => f ≠ 0), (((Finset.range L).filter (fun n : ℕ =>
          circleNorm (∑ R, (f R : ℝ) * csampRowValue α mm R ((A₀ + n : ℤ) : ℝ)) < err)).card
            : ℝ) := by exact_mod_cast hcnt
    _ ≤ ∑ _f ∈ box.filter (fun f => f ≠ 0), 10 * (L : ℝ) * err := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨hfb, hf0⟩ := Finset.mem_filter.mp hf
        exact hper f hf0 (hbd f hfb)
    _ = ((box.filter (fun f => f ≠ 0)).card : ℝ) * (10 * L * err) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (box.card : ℝ) * (10 * L * err) := by
        gcongr
        exact Finset.filter_subset _ _
    _ ≤ 3 ^ nB * N ^ (Kr ^ 2 * nB) * (10 * L * err) := by gcongr
    _ = L * (10 * 3 ^ nB * N ^ (Kr ^ 2 * nB - Kr ^ 4)) := by
        rw [herr, Real.rpow_sub hN0, Real.rpow_neg hN0.le]; ring
    _ ≤ L * N ^ (-(10 * Kr)) := by gcongr

end GelfondSarnak.PisotNumeration
