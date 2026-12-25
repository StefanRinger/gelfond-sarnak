import GelfondSarnak.AutomaticOrbits.PrimeLevel

/-!
# Proof of `PrimeShiftLevelStatement` from `ZOneComparisonStatement`

Paper, proof of Theorem `thm:automatic-prime`, coordinate case: the display
`X⁻¹∑_{n≤X} Λ(n) a(P(n)+b) = c(b) + O(q^{−δl} + X^{−η₀}) + O(B R X^{−γ})` with the level `l`
chosen by `q^l ≍ X^{γ/2}`. The three steps are `PrimeLevel.comparison_step`
(`b:z1-comparison`), `PrimeLevel.structured_to_periodic` with
`PrimeLevel.lowReset_count_bound` (Equation (P), `b:z1-pull`) and
`PrimeLevel.periodic_mangoldt_sum_bound` (`a:grh-progression`).

Main results:
* `PrimeLevel.primeShiftLevel_normalized`: output rows of modulus at most one.
* `primeShiftLevel_of (hC : ZOneComparisonStatement) : PrimeShiftLevelStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace PrimeLevel

/-- Paper: proof of `thm:automatic-prime` (coordinate case), the level estimate for output rows
of modulus at most one. -/
theorem primeShiftLevel_normalized (hC : ZOneComparisonStatement) {q : ℕ} (hq : 2 ≤ q)
    {S : Type} [Fintype S] [DecidableEq S] (M : Automaton q S) (o : S → ℂ)
    (ho : ∀ s, ‖o s‖ ≤ 1) (hzero : ∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s)
    (hmeans : ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean (M.lsdOutput hq o) R r)
    (P : Polynomial ℚ) (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' → X' ≤ X ^ 2 →
      ∀ b : ℕ, (b : ℝ) ≤ X ^ B₀ →
        ‖primeShiftSum (M.lsdOutput hq o) P b X / X -
            primeShiftSum (M.lsdOutput hq o) P b X' / X'‖ ≤ K * X ^ (-η) := by
  set F := M.resetFrame (by omega : 0 < q) with hF
  set D := F.incrementOrder hq with hDdef
  have hD : 0 < D := F.incrementOrder_pos hq
  obtain ⟨η₁, C₁, hη₁, hC₁, hcmp⟩ := comparison_step hC hq M F P hP hdeg hPn B₀ hB₀
  obtain ⟨s, c, hs, hc, hbad⟩ := lowReset_count_bound hq F P hP hdeg
  obtain ⟨d, hd, hdper⟩ := polynomial_residue_periodic P hP
  obtain ⟨CG, hCG, hgrh⟩ := periodic_mangoldt_sum_bound
  set γ := GRH.progressionExponent with hγdef
  have hγ : 0 < γ := by rw [hγdef, GRH.progressionExponent]; norm_num
  have hγ1 : γ ≤ 1 := by rw [hγdef, GRH.progressionExponent]; norm_num
  have hm : ∀ L : ℕ, ∀ res : ZMod (D * q ^ L), ∃ c : ℂ,
      Tendsto (progressionMean (M.lsdOutput hq o) (D * q ^ L) res) atTop (nhds c) :=
    fun L res => hmeans _ (Nat.mul_pos hD (pow_pos (by omega) L)) res
  choose mean hmean using hm
  have htest : ∀ a : ↥(Set.range o), ‖(a : ℂ)‖ ≤ 1 := by
    rintro ⟨_, s, rfl⟩
    exact ho s
  set E : ℕ := d * D with hEdef
  have hE : 1 ≤ E := Nat.mul_pos hd hD
  have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  set η := levelExponent η₁ γ s with hηdef
  have hη : 0 < η := levelExponent_pos hη₁ hγ hs
  have hη1 : η ≤ 1 := by
    have : η ≤ γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  set K₂ := C₁ + 4 * c * (2 * (E : ℝ) * q) ^ s * η⁻¹ + 8 * η⁻¹ + CG with hK₂def
  have hK₂ : 0 ≤ K₂ := by positivity
  set X₀ : ℝ := max 2 ((2 * (E : ℝ)) ^ (2 / γ)) with hX₀
  have hX₀2 : 2 ≤ X₀ := le_max_left _ _
  set cψ : ℝ := Real.log 4 + 4 with hcψdef
  have hcψ : 0 ≤ cψ := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine ⟨η, 2 * K₂ + 1 + 2 * cψ * X₀ ^ η, hη, ?_⟩
  intro X hX X' hXX' hX'X b hb
  have hX0 : 0 < X := by linarith
  have hX'0 : 0 < X' := by linarith
  have hXη : 0 < X ^ (-η) := Real.rpow_pos_of_pos hX0 _
  have hX₀η : 0 ≤ X₀ ^ η := by positivity
  by_cases hsmall : X < X₀
  · -- small scales: the trivial Chebyshev bound
    have ha : ∀ n, ‖M.lsdOutput hq o ((intEval P n).toNat + b)‖ ≤ 1 := fun n => ho _
    have hY : ∀ Y : ℝ, 0 < Y → ‖primeShiftSum (M.lsdOutput hq o) P b Y / (Y : ℂ)‖ ≤ cψ := by
      intro Y hY0
      have h1 := norm_mangoldt_sum_le_psi
        (fun n => M.lsdOutput hq o ((intEval P n).toNat + b)) ha hY0.le
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0, div_le_iff₀ hY0]
      unfold primeShiftSum
      linarith
    have hone : 1 ≤ X₀ ^ η * X ^ (-η) := by
      have h1 : X ^ η ≤ X₀ ^ η := Real.rpow_le_rpow hX0.le hsmall.le hη.le
      have h2 : X ^ η * X ^ (-η) = 1 := by
        rw [← Real.rpow_add hX0, add_neg_cancel, Real.rpow_zero]
      nlinarith
    calc ‖primeShiftSum (M.lsdOutput hq o) P b X / X -
          primeShiftSum (M.lsdOutput hq o) P b X' / X'‖
        ≤ ‖primeShiftSum (M.lsdOutput hq o) P b X / X‖ +
          ‖primeShiftSum (M.lsdOutput hq o) P b X' / X'‖ := norm_sub_le _ _
      _ ≤ cψ + cψ := add_le_add (hY X hX0) (hY X' hX'0)
      _ ≤ 2 * cψ * (X₀ ^ η * X ^ (-η)) := by nlinarith
      _ ≤ (2 * K₂ + 1 + 2 * cψ * X₀ ^ η) * X ^ (-η) := by nlinarith
  · push Not at hsmall
    -- the level `l` with `q^l ≍ X^{γ/2}`
    have hXg : (2 * (E : ℝ)) ≤ X ^ (γ / 2) := by
      have h1 : (2 * (E : ℝ)) ^ (2 / γ) ≤ X := (le_max_right _ _).trans hsmall
      calc (2 * (E : ℝ)) = ((2 * (E : ℝ)) ^ (2 / γ)) ^ (γ / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            rw [show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ X ^ (γ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have hXg0 : 0 < X ^ (γ / 2) := Real.rpow_pos_of_pos hX0 _
    have hE0 : (0 : ℝ) < E := by linarith
    set m : ℕ := ⌊X ^ (γ / 2) / E⌋₊ with hmdef
    have hm2 : 2 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hE0]; push_cast; linarith)
    set L := Nat.log q m with hL
    have hqL1 : q ^ L ≤ m := Nat.pow_log_le_self q (by omega)
    have hqL2 : m < q ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
    set Q : ℝ := (q : ℝ) ^ L with hQ
    have hQ0 : 0 < Q := pow_pos (by linarith) L
    have hQ1 : (E : ℝ) * Q ≤ X ^ (γ / 2) := by
      have h1 : ((q ^ L : ℕ) : ℝ) ≤ X ^ (γ / 2) / E :=
        (Nat.cast_le.2 hqL1).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hE0] at h1
      push_cast at h1
      linarith
    have hQ2 : X ^ (γ / 2) / (2 * E * q) ≤ Q := by
      have h1 : X ^ (γ / 2) / E < m + 1 := Nat.lt_floor_add_one _
      have h2 : ((m : ℕ) : ℝ) + 1 ≤ ((q ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast hqL2
      push_cast at h2
      have h3 : X ^ (γ / 2) / E ≤ q * Q := by rw [hQ, ← pow_succ']; linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hE0] at h3
      nlinarith
    -- the periodic sequence of `n`
    set R : ℕ := d * (D * q ^ L) with hR
    have hR1 : 1 ≤ R := Nat.mul_pos hd (Nat.mul_pos hD (pow_pos (by omega) L))
    have hRE : (R : ℝ) = E * Q := by
      simp only [hR, hEdef, hQ]
      push_cast
      ring
    set h : ℕ → ℂ := fun n => F.periodicStructuredTable hq L (mean L)
      ((intEval P n + b : ℤ) : ZMod (D * q ^ L)) with hh
    have hhb : ∀ n, ‖h n‖ ≤ 1 := fun n =>
      F.norm_periodicStructuredTable_le_one hq (rangeOut o) (fun a => (a : ℂ)) htest L
        (mean L) (hmean L) _
    have hhper : ∀ n, 1 ≤ n → h (n + R) = h n := by
      intro n hn
      simp only [hh]
      rw [hdper (D * q ^ L) b n hn]
    obtain ⟨ch, hch, hchb⟩ := hgrh R hR1 h hhb hhper
    -- one scale `Y ∈ [X, X²]`
    have hscale : ∀ Y : ℝ, X ≤ Y → Y ≤ X ^ 2 →
        ‖primeShiftSum (M.lsdOutput hq o) P b Y / (Y : ℂ) -
          (((⌊Y⌋₊ : ℝ) / Y : ℝ) : ℂ) * ch‖ ≤ K₂ * X ^ (-η) := by
      intro Y hXY hYX
      have hY2 : 2 ≤ Y := hX.trans hXY
      have hY0 : 0 < Y := by linarith
      have hbY : (b : ℝ) ≤ Y ^ B₀ := hb.trans (Real.rpow_le_rpow hX0.le hXY hB₀.le)
      have e1 := hcmp o ho hzero Y hY2 b hbY
      have e2 := structured_to_periodic hq M F o ho hzero L (mean L) (hmean L) P hPn b ⌊Y⌋₊
      have e3 := hchb Y hY2 (by
        calc (R : ℝ) = E * Q := hRE
          _ ≤ X ^ (γ / 2) := hQ1
          _ ≤ X ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ Y ^ γ := Real.rpow_le_rpow hX0.le hXY hγ.le)
      have hsplit := norm_div_sub_le hY0 ⌊Y⌋₊ e1 e2 e3
      refine hsplit.trans (le_trans ?_ (scale_error_le hqR hER hγ hγ1 hs hc hC₁ hCG.le hη₁
        (by linarith) hXY hYX hQ1 hQ2))
      have hcount := hbad L ⌊Y⌋₊ b
      have hN2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
      have hNpos : (0 : ℝ) < ⌊Y⌋₊ := by exact_mod_cast (show 0 < ⌊Y⌋₊ by omega)
      have hNY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0.le
      have hlogN : Real.log ⌊Y⌋₊ ≤ Real.log Y := Real.log_le_log hNpos hNY
      have hlogN0 : 0 ≤ Real.log ⌊Y⌋₊ :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊Y⌋₊ by omega))
      have hQs : 0 ≤ Q ^ (-s) := by positivity
      have hcard0 : (0 : ℝ) ≤ (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => lowResetResidue
          (by omega : 0 < q) F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ) :=
        Nat.cast_nonneg _
      have hB : 2 * (Real.log ⌊Y⌋₊ * (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => lowResetResidue
          (by omega : 0 < q) F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ)) ≤
          2 * Real.log Y * (c * Y * Q ^ (-s) + 2 * Q) := by
        have h1 : (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => lowResetResidue
            (by omega : 0 < q) F.resetDigits L ((intEval P n + b : ℤ) : ZMod (q ^ L)))).card : ℝ) ≤
            c * Y * Q ^ (-s) + 2 * Q := by
          refine hcount.trans ?_
          have : c * ⌊Y⌋₊ * Q ^ (-s) ≤ c * Y * Q ^ (-s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNY hc) hQs
          linarith
        have h2 := mul_le_mul hlogN h1 hcard0 (Real.log_nonneg (by linarith))
        linarith
      have hA : C₁ * Y ^ (1 - η₁) = C₁ * Y ^ (-η₁) * Y := by
        rw [show 1 - η₁ = -η₁ + 1 by ring, Real.rpow_add hY0, Real.rpow_one]
        ring
      have hCc : (R : ℝ) * (CG * Y ^ (1 - γ)) = E * Q * CG * Y ^ (-γ) * Y := by
        rw [hRE, show 1 - γ = -γ + 1 by ring, Real.rpow_add hY0, Real.rpow_one]
        ring
      rw [hA, hCc, div_le_iff₀ hY0]
      have hexp : (C₁ * Y ^ (-η₁) + 2 * Real.log Y * (c * Q ^ (-s) + 2 * Q / Y) +
          E * Q * CG * Y ^ (-γ)) * Y = C₁ * Y ^ (-η₁) * Y +
            2 * Real.log Y * (c * Y * Q ^ (-s) + 2 * Q) + E * Q * CG * Y ^ (-γ) * Y := by
        field_simp
      rw [hexp]
      linarith
    -- the two scales
    have hfloor := floor_div_sub_le (by linarith : (1 : ℝ) ≤ X) hXX'
    have hinv : 1 / X ≤ X ^ (-η) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hmid : ‖((((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) - (((⌊X'⌋₊ : ℝ) / X' : ℝ) : ℂ)) * ch‖ ≤
        X ^ (-η) := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |(⌊X⌋₊ : ℝ) / X - (⌊X'⌋₊ : ℝ) / X'| * ‖ch‖ ≤ (1 / X) * 1 :=
            mul_le_mul hfloor hch (norm_nonneg _) (by positivity)
        _ ≤ X ^ (-η) := by rw [mul_one]; exact hinv
    have hident : primeShiftSum (M.lsdOutput hq o) P b X / X -
        primeShiftSum (M.lsdOutput hq o) P b X' / X' =
        (primeShiftSum (M.lsdOutput hq o) P b X / (X : ℂ) -
          (((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) * ch) -
        (primeShiftSum (M.lsdOutput hq o) P b X' / (X' : ℂ) -
          (((⌊X'⌋₊ : ℝ) / X' : ℝ) : ℂ) * ch) +
        ((((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) - (((⌊X'⌋₊ : ℝ) / X' : ℝ) : ℂ)) * ch := by ring
    rw [hident]
    have hXX2 : X ≤ X ^ 2 := by
      calc X = X * 1 := (mul_one X).symm
        _ ≤ X * X := mul_le_mul_of_nonneg_left (by linarith) hX0.le
        _ = X ^ 2 := (sq X).symm
    have h1 := hscale X le_rfl hXX2
    have h2 := hscale X' hXX' hX'X
    calc ‖_ - _ + _‖ ≤ ‖_ - _‖ + ‖((((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) -
          (((⌊X'⌋₊ : ℝ) / X' : ℝ) : ℂ)) * ch‖ := norm_add_le _ _
      _ ≤ (K₂ * X ^ (-η) + K₂ * X ^ (-η)) + X ^ (-η) :=
          add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hmid
      _ = (2 * K₂ + 1) * X ^ (-η) := by ring
      _ ≤ (2 * K₂ + 1 + 2 * cψ * X₀ ^ η) * X ^ (-η) := by
          have : 0 ≤ 2 * cψ * X₀ ^ η := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hXη.le

end PrimeLevel

open PrimeLevel

/-- Paper: proof of `thm:automatic-prime` (coordinate case). The level estimate
`PrimeShiftLevelStatement` follows from Proposition `b:z1-comparison`, Equation (P),
`b:z1-pull` and Lemma `a:grh-progression` (proved, `Unconditional.grhDirichlet`). -/
theorem primeShiftLevel_of (hC : ZOneComparisonStatement) : PrimeShiftLevelStatement := by
  intro q hq S _ _ M o hzero hmeans P hP hdeg hPn B₀ hB₀
  set D₀ : ℝ := ∑ s, ‖o s‖ + 1 with hD₀def
  have hD₀ : 0 < D₀ := by positivity
  have hD₀C : (D₀ : ℂ) ≠ 0 := by exact_mod_cast hD₀.ne'
  set o₁ : S → ℂ := fun s => o s / (D₀ : ℂ) with ho₁def
  have ho₁ : ∀ s, ‖o₁ s‖ ≤ 1 := by
    intro s
    simp only [ho₁def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD₀]
    rw [div_le_one hD₀]
    have := Finset.single_le_sum (fun s _ => norm_nonneg (o s)) (Finset.mem_univ s)
    linarith
  have hzero₁ : ∀ s, o₁ (M.step ⟨0, by omega⟩ s) = o₁ s := fun s => by
    simp only [ho₁def, hzero s]
  have hlsd : ∀ n, M.lsdOutput hq o₁ n = M.lsdOutput hq o n / (D₀ : ℂ) := fun n => rfl
  have hmeans₁ : ∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean (M.lsdOutput hq o₁) R r := by
    intro R hR r
    obtain ⟨c, hc⟩ := hmeans R hR r
    refine ⟨c / (D₀ : ℂ), ?_⟩
    have hfun : progressionMean (M.lsdOutput hq o₁) R r =
        fun N => progressionMean (M.lsdOutput hq o) R r N / (D₀ : ℂ) := by
      funext N
      unfold progressionMean
      simp only [hlsd, ← Finset.sum_div]
      ring
    rw [hfun]
    exact hc.div_const _
  obtain ⟨η, K, hη, hbound⟩ :=
    primeShiftLevel_normalized hC hq M o₁ ho₁ hzero₁ hmeans₁ P hP hdeg hPn B₀ hB₀
  refine ⟨η, D₀ * K, hη, fun X hX X' hXX' hX'X b hb => ?_⟩
  have hsum : ∀ Y, primeShiftSum (M.lsdOutput hq o) P b Y =
      (D₀ : ℂ) * primeShiftSum (M.lsdOutput hq o₁) P b Y := by
    intro Y
    unfold primeShiftSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hlsd]
    field_simp
  rw [hsum, hsum, mul_div_assoc, mul_div_assoc, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hD₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound X hX X' hXX' hX'X b hb) hD₀.le

end GelfondSarnak.AutomaticOrbits
