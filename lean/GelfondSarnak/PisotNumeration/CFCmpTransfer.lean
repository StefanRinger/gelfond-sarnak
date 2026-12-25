import GelfondSarnak.PisotNumeration.CCharFinal

/-!
# The transfer of the proof of `c:pisot-character` (generic summand)

Paper, proof of Proposition `c:finite-state-comparison`: "Apply the transfer in the proof of
Theorem `c:pisot-character` with `Θ = 1`, this `σ`, `E = X^{-bζ₂σ/8}` and `U_ar = X^b`. It checks
the `E, E²` hypotheses of Lemma `a:l2-bilinear` and the weight transfer, including
coefficient-uniform twists and arbitrary progressions via Fourier expansion of absolute mass
one."

This is the transfer of `cchar_scale_bound`, `cchar_bound_of_box` for an arbitrary
one-bounded summand `g`:

* `CFCmpBoxAt g Z bexp κ Cb`: the Type I bound `|∑_{y ∈ J} g(my)| ≤ C_b (Z/m) Z^{-κ}` for
  `m ≤ Z^{2b}` and the averaged Type II bound
  `∑_{m₁,m₂} |∑_n g(m₁n) conj g(m₂n)| ≤ C_b M² Y Z^{-κ}` on the boxes `M, Y > Z^b/2`, `MY ≍ Z`;
* `cfcmp_scale_bound`: box bounds for all linear twists `g(n) e(θ'n)` give all five weights on
  every progression of a dyadic interval (`a:l2-bilinear`, `a:weight-transfer`);
* `cfcmp_dyadic_bound`: box bounds at all scales `X^{1/2} ≤ Z ≤ X` give
  `|∑_{n ∈ I ∩ 𝒫, n ≤ X} h(n) g(n)| ≤ C X log⁶(2X) X^{-κ/4}`;
* `cfcmp_log_pow_le`: `log⁶(2X) ≤ (12/κ)⁶ (2X)^{κ/8}`, to absorb the logarithms.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Targets GelfondSarnak.Transfer
  Finset

open scoped ComplexConjugate

/-- Type I and averaged Type II box bounds at the scale `Z` with the saving `Z^{-κ}`. -/
def CFCmpBoxAt (g : ℕ → ℂ) (Z bexp κ Cb : ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Z ^ (2 * bexp) → ∀ J : SummationInterval (Z / m),
      ‖∑ y ∈ J.indices, g (m * y)‖ ≤ Cb * (Z / m) * Z ^ (-κ)) ∧
  (∀ (interval : SummationInterval Z) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
      Z ^ bexp / 2 < (M : ℝ) → Z ^ bexp / 2 < (Y : ℝ) → Z / 4 < (M : ℝ) * Y →
      (M : ℝ) * Y < 2 * Z →
      ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices, g (m₁ * n) * conj (g (m₂ * n))‖ ≤
        Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ))

/-- Paper: c:pisot-character (proof), one dyadic scale, for a one-bounded summand `g`: box
bounds for all linear twists `g(n) e(θ'n)` give all five weights on every progression of an
interval at scale `Z`, `≤ 204800 C Z E log⁶(2Z)` with `E = Z^{-κ/2}`. -/
theorem cfcmp_scale_bound {g : ℕ → ℂ} {bexp κ Cb Z : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hg : ∀ n, ‖g n‖ ≤ 1) (hZ3 : 3 ≤ Z)
    (hbox : ∀ θ' : ℝ, CFCmpBoxAt (fun n => g n * e (θ' * (n : ℝ))) Z bexp κ Cb)
    (interval : SummationInterval Z) (weight : ArithmeticWeight) (d : ℕ) [NeZero d]
    (a : ZMod d) :
    ‖progressionWeightedIntervalSum g interval weight d a‖ ≤
      204800 * max 1 Cb * Z * Z ^ (-(κ / 2)) * Real.log (2 * Z) ^ 6 := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  set E := Z ^ (-(κ / 2)) with hE
  set C := max 1 Cb with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCb : Cb ≤ C := le_max_right _ _
  have hE0 : 0 ≤ E := Real.rpow_nonneg hZ0.le _
  have hE2 : E ^ 2 = Z ^ (-κ) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have hEZ : Z ^ (-κ) ≤ E := cchar_rpow_neg_mono hZ1 (by linarith)
  have hU1 : 1 ≤ Z ^ bexp := Real.one_le_rpow hZ1 hb0.le
  have hUZ : Z ^ bexp ≤ Z ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 hb1
  have hElow : Z ^ (-1 / 4 : ℝ) ≤ E := Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hEup : E ≤ 1 := by
    rw [hE]; exact Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by linarith)
  have hU2 : (Z ^ bexp) ^ 2 = Z ^ (2 * bexp) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have htypes : ∀ θ' : ℝ,
      TypeIEstimate Z (Z ^ bexp) E C (fun n => g n * e (θ' * (n : ℝ))) ∧
      TypeIIEstimate Z (Z ^ bexp) E C (fun n => g n * e (θ' * (n : ℝ))) := by
    intro θ'
    obtain ⟨hI, hII⟩ := hbox θ'
    refine ⟨cchar_typeI fun m hm hmU J => ?_, cchar_typeII hE0 (by linarith) fun interval M Y
      hM hY hMU hYU hXY hYX => ?_⟩
    · refine (hI m hm (by rwa [← hU2]) J).trans ?_
      have hzm : 0 ≤ Z / m := div_nonneg hZ0.le (Nat.cast_nonneg _)
      have hz : 0 ≤ Z ^ (-κ) := Real.rpow_nonneg hZ0.le _
      calc Cb * (Z / m) * Z ^ (-κ) ≤ C * (Z / m) * Z ^ (-κ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hzm) hz
        _ ≤ C * (Z / m) * E := mul_le_mul_of_nonneg_left hEZ (by positivity)
    · refine (hII interval M Y hM hY hMU hYU hXY hYX).trans ?_
      rw [hE2]
      have hz : 0 ≤ Z ^ (-κ) := Real.rpow_nonneg hZ0.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCb (by positivity)) (Nat.cast_nonneg _)) hz
  have hmain := common_weight_transfer_progressions hZ3 hU1 hUZ hElow hEup hC1 hg
    (fun θ' => (htypes θ').1) (fun θ' => (htypes θ').2) interval d a
  have hlog : 1 ≤ Real.log (2 * Z) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  by_cases hw : weight = .unit
  · subst hw
    refine hmain.1.trans ?_
    have h6 : 1 ≤ Real.log (2 * Z) ^ 6 := one_le_pow₀ hlog
    have h0 : 0 ≤ C * Z * E := by positivity
    nlinarith
  · exact (hmain.2 weight hw).trans (le_of_eq (by ring))

/-- `log⁶(2X) ≤ (12/κ)⁶ (2X)^{κ/8}` for `X ≥ 1`. -/
theorem cfcmp_log_pow_le {κ X : ℝ} (hκ : 0 < κ) (hX : 1 ≤ X) :
    Real.log (2 * X) ^ 6 ≤ (48 / κ) ^ 6 * (2 * X) ^ (κ / 8) := by
  have h2X : 0 ≤ 2 * X := by linarith
  have hl0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hle := Real.log_le_rpow_div h2X (show 0 < κ / 48 by positivity)
  have h1 : Real.log (2 * X) ≤ (48 / κ) * (2 * X) ^ (κ / 48) := by
    calc Real.log (2 * X) ≤ (2 * X) ^ (κ / 48) / (κ / 48) := hle
      _ = (48 / κ) * (2 * X) ^ (κ / 48) := by field_simp
  have h2 : Real.log (2 * X) ^ 6 ≤ ((48 / κ) * (2 * X) ^ (κ / 48)) ^ 6 :=
    pow_le_pow_left₀ hl0 h1 6
  have h3 : ((48 / κ) * (2 * X) ^ (κ / 48)) ^ 6 = (48 / κ) ^ 6 * (2 * X) ^ (κ / 8) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * X) ^ (κ / 48)), ← Real.rpow_mul h2X]
    congr 2; push_cast; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-character (proof), the dyadic and progression assembly, for a one-bounded
summand `g` with box bounds (for all linear twists) at every scale `X^{1/2} ≤ Z ≤ X`,
`Z ≥ Z₀`: `|∑_{n ∈ I ∩ 𝒫, n ≤ X} h(n) g(n)| ≤ C X log⁶(2X) X^{-κ/4}` for the five weights. -/
theorem cfcmp_dyadic_bound {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
      (∀ Z : ℝ, Z₀ ≤ Z → X ^ (1 / 2 : ℝ) ≤ Z → Z ≤ X →
        ∀ θ' : ℝ, CFCmpBoxAt (fun n => g n * e (θ' * (n : ℝ))) Z bexp κ Cb) →
      ∀ (w : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n‖ ≤
          C * X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4)) := by
  classical
  set Z₁ : ℝ := max Z₀ 3 with hZ₁
  set X₁ : ℝ := Z₁ ^ 2 with hX₁
  set K : ℝ := 204800 * max 1 Cb with hK
  have hK0 : 0 ≤ K := by have : (0 : ℝ) ≤ max 1 Cb := le_trans zero_le_one (le_max_left _ _)
                         positivity
  have hZ₁3 : 3 ≤ Z₁ := le_max_right _ _
  have hX₁0 : 0 < X₁ := by positivity
  set C : ℝ := 4 + 2 * K + 2 * X₁ ^ (κ / 4) with hC
  have hX₁c : 0 ≤ X₁ ^ (κ / 4) := Real.rpow_nonneg hX₁0.le _
  refine ⟨C, by positivity, ?_⟩
  intro X hX g hg hbox w cut hl hu
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlog := cchar_log_ge_one hX
  have hlog6 : 1 + Real.log (2 * X) ≤ 2 * Real.log (2 * X) ^ 6 := by
    have : Real.log (2 * X) ≤ Real.log (2 * X) ^ 6 := by
      calc Real.log (2 * X) = Real.log (2 * X) ^ 1 := (pow_one _).symm
        _ ≤ Real.log (2 * X) ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
    linarith
  have hL6 : 0 ≤ Real.log (2 * X) ^ 6 := by positivity
  have hXc : 0 ≤ X ^ (-(κ / 4)) := Real.rpow_nonneg hX0.le _
  have hwb : ∀ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * g n‖ ≤ 1 + Real.log (2 * X) := by
    intro n hn
    rw [norm_mul]
    have : n ≤ ⌊X⌋₊ := (mem_Icc.mp (mem_filter.mp hn).1).2
    have : (n : ℝ) ≤ X := (Nat.cast_le.mpr this).trans (Nat.floor_le hX0.le)
    have h1 := cchar_weight_norm_le hX1 w n (by linarith)
    have h2 := hg n
    have h3 : 0 ≤ 1 + Real.log (2 * X) := by linarith
    calc ‖(w.value n : ℂ)‖ * ‖g n‖ ≤ (1 + Real.log (2 * X)) * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) h3
      _ = _ := mul_one _
  by_cases hXs : X < X₁
  · -- small `X`: the trivial bound
    have hcard : ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
      have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
        have hsub : cut.indices ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := fun n hn => (mem_filter.mp hn).1
        have := card_le_card hsub
        simpa using this
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hX0.le)
    have htriv : ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n‖ ≤
        X * (1 + Real.log (2 * X)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * g n‖
          ≤ ∑ _n ∈ cut.indices ⌊X⌋₊, (1 + Real.log (2 * X)) := sum_le_sum hwb
        _ = (cut.indices ⌊X⌋₊).card * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ X * (1 + Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)
    have hone : 1 ≤ X₁ ^ (κ / 4) * X ^ (-(κ / 4)) := by
      have h2 : X₁ ^ (-(κ / 4)) ≤ X ^ (-(κ / 4)) :=
        Real.rpow_le_rpow_of_nonpos hX0 hXs.le (by linarith)
      have h3 : X₁ ^ (κ / 4) * X₁ ^ (-(κ / 4)) = 1 := by
        rw [← Real.rpow_add hX₁0]; simp
      calc (1 : ℝ) = X₁ ^ (κ / 4) * X₁ ^ (-(κ / 4)) := h3.symm
        _ ≤ X₁ ^ (κ / 4) * X ^ (-(κ / 4)) := mul_le_mul_of_nonneg_left h2 hX₁c
    refine htriv.trans ?_
    calc X * (1 + Real.log (2 * X)) ≤ X * (2 * Real.log (2 * X) ^ 6) :=
          mul_le_mul_of_nonneg_left hlog6 hX0.le
      _ = 2 * X * Real.log (2 * X) ^ 6 * 1 := by ring
      _ ≤ 2 * X * Real.log (2 * X) ^ 6 * (X₁ ^ (κ / 4) * X ^ (-(κ / 4))) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = (2 * X₁ ^ (κ / 4)) * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by ring
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4)) := by ring
  · -- large `X`: the dyadic blocks above `X^{1/2}`
    push Not at hXs
    set Y0 : ℝ := X ^ (1 / 2 : ℝ) with hY0
    have hY0Z : Z₁ ≤ Y0 := by
      have h := Real.rpow_le_rpow hX₁0.le hXs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [hX₁, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show
        ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
    have hY00 : 0 < Y0 := by linarith
    have hY0X : Y0 ≤ X := by
      rw [hY0]
      calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    set d := cut.modulus with hd
    have : NeZero d := ⟨by have := cut.modulus_pos; omega⟩
    set a : ZMod d := (cut.residue : ZMod d) with ha
    set l := ⌈cut.lower⌉₊ with hl'
    set u := ⌊cut.upper⌋₊ with hu'
    set G : ℕ → ℂ := fun n => if (n : ZMod d) = a then (w.value n : ℂ) * g n else 0 with hG
    have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * g n = ∑ n ∈ Icc l u, G n := by
      rw [cchar_cut_indices cut hl hu, sum_filter]
    have hIcc : ∀ n ∈ Icc l u, (n : ℝ) ≤ X := by
      intro n hn
      have h2 := (mem_Icc.mp hn).2
      have hu0 : 0 ≤ cut.upper := by
        by_contra hneg; push Not at hneg
        have h0 : u = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h1 := (mem_Icc.mp hn).1
        have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by
          rw [hl']; exact (Nat.ceil_pos.mpr (by linarith)).ne')
        omega
      exact ((Nat.le_floor_iff hu0).mp h2).trans hu
    have hGb : ∀ n ∈ Icc l u, ‖G n‖ ≤ 1 + Real.log (2 * X) := by
      intro n hn
      have hlogn : 0 ≤ Real.log (2 * X) := by linarith
      rw [hG]; dsimp only
      split_ifs
      · rw [norm_mul]
        have h1 := cchar_weight_norm_le hX1 w n (by linarith [hIcc n hn])
        calc ‖(w.value n : ℂ)‖ * ‖g n‖ ≤ (1 + Real.log (2 * X)) * 1 :=
              mul_le_mul h1 (hg n) (norm_nonneg _) (by linarith)
          _ = _ := mul_one _
      · simp; linarith
    rw [hsum, ← sum_filter_add_sum_filter_not (Icc l u) (fun n : ℕ => (n : ℝ) < Y0)]
    refine (norm_add_le _ _).trans ?_
    -- the initial range
    have hinit : ‖∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), G n‖ ≤
        4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0) ⊆ range (⌊Y0⌋₊ + 1) := by
        intro n hn
        rw [mem_range]
        have := Nat.le_floor (mem_filter.1 hn).2.le
        omega
      have hcard : (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) ≤ Y0 + 1 := by
        have h1 := card_le_card hsub
        rw [card_range] at h1
        have h2 : ((⌊Y0⌋₊ + 1 : ℕ) : ℝ) ≤ Y0 + 1 := by
          push_cast; linarith [Nat.floor_le hY00.le]
        exact (by exact_mod_cast h1 : (_ : ℝ) ≤ ((⌊Y0⌋₊ + 1 : ℕ) : ℝ)).trans h2
      have hYX : Y0 ≤ X * X ^ (-(κ / 4)) := by
        rw [hY0]
        calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 - κ / 4) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = X * X ^ (-(κ / 4)) := by
              rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
      calc ∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), ‖G n‖
          ≤ ∑ _n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), (1 + Real.log (2 * X)) :=
            sum_le_sum fun n hn => hGb n (mem_filter.mp hn).1
        _ = (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) *
            (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Y0 + 1) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul hcard hlog6 (by linarith) (by linarith)
        _ ≤ (2 * Y0) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * (Y0 * Real.log (2 * X) ^ 6) := by ring
        _ ≤ 4 * ((X * X ^ (-(κ / 4))) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYX hL6) (by norm_num)
        _ = 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by ring
    -- the blocks
    set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
    have hmaps : ∀ n ∈ (Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0),
        Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ ∈ range Nb := by
      intro n hn
      rw [mem_range, hNb, Nat.lt_succ_iff]
      refine Nat.log_mono_right (Nat.floor_le_floor ?_)
      exact div_le_div_of_nonneg_right (hIcc n (mem_filter.mp hn).1) hY00.le
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hblock : ∀ i ∈ range Nb,
        ‖∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), G n‖ ≤
          K * (Y0 * 2 ^ i) * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6 := by
      intro i hi
      rw [cchar_block_fiber hY00]
      set Z := Y0 * 2 ^ i with hZ
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hZY : Y0 ≤ Z := by rw [hZ]; nlinarith
      have hZX : Z ≤ X := cchar_block_le hY00 hY0X (by rw [mem_range] at hi; omega)
      have hZ₀ : Z₀ ≤ Z := (le_max_left _ _).trans (hY0Z.trans hZY)
      have hZ3 : 3 ≤ Z := hZ₁3.trans (hY0Z.trans hZY)
      have heq : ∑ n ∈ (ccharBlock Y0 l u i).indices, G n =
          progressionWeightedIntervalSum g (ccharBlock Y0 l u i) w d a := by
        unfold progressionWeightedIntervalSum
        rw [hG, sum_filter]
      rw [heq]
      have hb := cfcmp_scale_bound hb0 hb1 hκ0 hκ1 hg hZ3 (hbox Z hZ₀ hZY hZX)
        (ccharBlock Y0 l u i) w d a
      refine hb.trans ?_
      have hZ0 : 0 < Z := by linarith
      have hpow : Z ^ (-(κ / 2)) ≤ X ^ (-(κ / 4)) := by
        have h1 : Z ^ (-(κ / 2)) ≤ Y0 ^ (-(κ / 2)) :=
          Real.rpow_le_rpow_of_nonpos hY00 hZY (by linarith)
        have h2 : Y0 ^ (-(κ / 2)) = X ^ (-(κ / 4)) := by
          rw [hY0, ← Real.rpow_mul hX0.le]; congr 1; ring
        linarith
      have hlogZ : Real.log (2 * Z) ^ 6 ≤ Real.log (2 * X) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) 6
      have hZc : 0 ≤ Z ^ (-(κ / 2)) := Real.rpow_nonneg hZ0.le _
      calc 204800 * max 1 Cb * Z * Z ^ (-(κ / 2)) * Real.log (2 * Z) ^ 6
          = K * Z * Z ^ (-(κ / 2)) * Real.log (2 * Z) ^ 6 := by rw [hK]
        _ ≤ K * Z * X ^ (-(κ / 4)) * Real.log (2 * Z) ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ K * Z * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6 :=
            mul_le_mul_of_nonneg_left hlogZ (by positivity)
    have hblocks : ‖∑ i ∈ range Nb, ∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
          (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), G n‖ ≤
        2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hblock).trans ?_)
      have hgeom := cchar_block_geom hY00 hY0X
      have : ∑ i ∈ range Nb, K * (Y0 * 2 ^ i) * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6 =
          (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6) := by
        rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
      rw [this]
      calc (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6)
          ≤ (2 * X) * (K * X ^ (-(κ / 4)) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = 2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by ring
    have hpos : 0 ≤ X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4)) := by positivity
    calc _ ≤ 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) +
          2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := add_le_add hinit hblocks
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4))) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hpos
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(κ / 4)) := by ring

end GelfondSarnak.PisotNumeration
