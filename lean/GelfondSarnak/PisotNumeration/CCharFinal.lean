import GelfondSarnak.PisotNumeration.CCharDyadic

/-!
# From the uniform box bounds to `PisotCharacterBound`

Paper, proof of Theorem `c:pisot-character`, last paragraph: progressions by the linear
Fourier expansion (inside `cchar_scale_bound`), then the dyadic summation; the exponent is
`c_2 = κ/4`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Targets Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cchar_log_ge_one {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-character, the dyadic and progression assembly: uniform box bounds (with
twist degree `max k 1`) give the character bound `PisotCharacterBound β c P S k`. -/
theorem cchar_bound_of_box {c : ℝ} {P : Polynomial ℚ} {S : Finset ℕ} {k : ℕ}
    {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hbb : CCharBoxBounds β c P S (max k 1) bexp κ Cb Z₀) :
    PisotCharacterBound β c P S k := by
  classical
  set Z₁ : ℝ := max Z₀ 3 with hZ₁
  set X₁ : ℝ := Z₁ ^ 2 with hX₁
  set c₂ : ℝ := κ / 4 with hc₂
  set K : ℝ := 204800 * max 1 Cb with hK
  have hK0 : 0 ≤ K := by have : (0 : ℝ) ≤ max 1 Cb := le_trans zero_le_one (le_max_left _ _)
                         positivity
  have hZ₁3 : 3 ≤ Z₁ := le_max_right _ _
  have hX₁0 : 0 < X₁ := by positivity
  set C : ℝ := 4 + 2 * K + 2 * X₁ ^ (c₂ / 4) with hC
  have hX₁c : 0 ≤ X₁ ^ (c₂ / 4) := Real.rpow_nonneg hX₁0.le _
  refine ⟨c₂, by positivity, C, by positivity, ?_⟩
  intro X hX w cut hl hu b θ Q hQ j₀ hj₀
  set jstar : Fin S.card := S.equivFin ⟨j₀, hj₀⟩ with hjstar
  have hen : ccharEnum S jstar = j₀ := by simp [ccharEnum, jstar]
  set Θ : ℝ := distZ ((resonanceD β : ℝ) * θ j₀) ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlog := cchar_log_ge_one hX
  have hlog6 : 1 + Real.log (2 * X) ≤ 2 * Real.log (2 * X) ^ 6 := by
    have : Real.log (2 * X) ≤ Real.log (2 * X) ^ 6 := by
      calc Real.log (2 * X) = Real.log (2 * X) ^ 1 := (pow_one _).symm
        _ ≤ Real.log (2 * X) ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
    linarith
  have hL6 : 0 ≤ Real.log (2 * X) ^ 6 := by positivity
  have hXc : 0 ≤ X ^ (-(c₂ * Θ)) := Real.rpow_nonneg hX0.le _
  have hwb : ∀ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * ccharF β c P S b θ Q n‖ ≤
      1 + Real.log (2 * X) := by
    intro n hn
    rw [norm_mul, cchar_norm_ccharF, mul_one]
    have : n ≤ ⌊X⌋₊ := (mem_Icc.mp (mem_filter.mp hn).1).2
    have : (n : ℝ) ≤ X := (Nat.cast_le.mpr this).trans (Nat.floor_le hX0.le)
    exact cchar_weight_norm_le hX1 w n (by linarith)
  change ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * ccharF β c P S b θ Q n‖ ≤ _
  by_cases hXs : X < X₁
  · -- small `X`: the trivial bound
    have hcard : ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
      have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
        have hsub : cut.indices ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := fun n hn => (mem_filter.mp hn).1
        have := card_le_card hsub
        simpa using this
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hX0.le)
    have htriv : ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * ccharF β c P S b θ Q n‖ ≤
        X * (1 + Real.log (2 * X)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * ccharF β c P S b θ Q n‖
          ≤ ∑ _n ∈ cut.indices ⌊X⌋₊, (1 + Real.log (2 * X)) := sum_le_sum hwb
        _ = (cut.indices ⌊X⌋₊).card * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ X * (1 + Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)
    have hone : 1 ≤ X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ)) := by
      have h1 : X ^ (-(c₂ / 4)) ≤ X ^ (-(c₂ * Θ)) := cchar_rpow_neg_mono hX1 (by nlinarith)
      have h2 : X₁ ^ (-(c₂ / 4)) ≤ X ^ (-(c₂ / 4)) :=
        Real.rpow_le_rpow_of_nonpos hX0 hXs.le (by nlinarith)
      have h3 : X₁ ^ (c₂ / 4) * X₁ ^ (-(c₂ / 4)) = 1 := by
        rw [← Real.rpow_add hX₁0]; simp
      calc (1 : ℝ) = X₁ ^ (c₂ / 4) * X₁ ^ (-(c₂ / 4)) := h3.symm
        _ ≤ X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) hX₁c
    refine htriv.trans ?_
    calc X * (1 + Real.log (2 * X)) ≤ X * (2 * Real.log (2 * X) ^ 6) :=
          mul_le_mul_of_nonneg_left hlog6 hX0.le
      _ = 2 * X * Real.log (2 * X) ^ 6 * 1 := by ring
      _ ≤ 2 * X * Real.log (2 * X) ^ 6 * (X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ))) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = (2 * X₁ ^ (c₂ / 4)) * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by ring
  · -- large `X`: the dyadic blocks above `X^{1/2}`
    push Not at hXs
    set Y0 : ℝ := X ^ (1 / 2 : ℝ) with hY0
    have hY0Z : Z₁ ≤ Y0 := by
      have h := Real.rpow_le_rpow hX₁0.le hXs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [hX₁, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show
        ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
    have hY00 : 0 < Y0 := by linarith
    have hY01 : 1 ≤ Y0 := by linarith
    have hY0X : Y0 ≤ X := by
      rw [hY0]
      calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    set d := cut.modulus with hd
    have : NeZero d := ⟨by have := cut.modulus_pos; omega⟩
    set a : ZMod d := (cut.residue : ZMod d) with ha
    set l := ⌈cut.lower⌉₊ with hl'
    set u := ⌊cut.upper⌋₊ with hu'
    set g : ℕ → ℂ := fun n => if (n : ZMod d) = a then
      (w.value n : ℂ) * ccharF β c P S b θ Q n else 0 with hg
    have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * ccharF β c P S b θ Q n =
        ∑ n ∈ Icc l u, g n := by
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
    have hgb : ∀ n ∈ Icc l u, ‖g n‖ ≤ 1 + Real.log (2 * X) := by
      intro n hn
      have hlogn : 0 ≤ Real.log (2 * X) := by linarith
      rw [hg]; dsimp only
      split_ifs
      · rw [norm_mul, cchar_norm_ccharF, mul_one]
        exact cchar_weight_norm_le hX1 w n (by linarith [hIcc n hn])
      · simp; linarith
    rw [hsum, ← sum_filter_add_sum_filter_not (Icc l u) (fun n : ℕ => (n : ℝ) < Y0)]
    refine (norm_add_le _ _).trans ?_
    -- the initial range
    have hinit : ‖∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), g n‖ ≤
        4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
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
      have hYX : Y0 ≤ X * X ^ (-(c₂ * Θ)) := by
        rw [hY0]
        calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 - c₂ * Θ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
          _ = X * X ^ (-(c₂ * Θ)) := by
              rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
      calc ∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), ‖g n‖
          ≤ ∑ _n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), (1 + Real.log (2 * X)) :=
            sum_le_sum fun n hn => hgb n (mem_filter.mp hn).1
        _ = (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) *
            (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Y0 + 1) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul hcard hlog6 (by linarith) (by linarith)
        _ ≤ (2 * Y0) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * (Y0 * Real.log (2 * X) ^ 6) := by ring
        _ ≤ 4 * ((X * X ^ (-(c₂ * Θ))) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYX hL6) (by norm_num)
        _ = 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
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
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), g n‖ ≤
          K * (Y0 * 2 ^ i) * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 := by
      intro i hi
      rw [cchar_block_fiber hY00]
      set Z := Y0 * 2 ^ i with hZ
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hZY : Y0 ≤ Z := by rw [hZ]; nlinarith
      have hZX : Z ≤ X := cchar_block_le hY00 hY0X (by rw [mem_range] at hi; omega)
      have hZ₀ : Z₀ ≤ Z := (le_max_left _ _).trans (hY0Z.trans hZY)
      have hZ3 : 3 ≤ Z := hZ₁3.trans (hY0Z.trans hZY)
      have heq : ∑ n ∈ (ccharBlock Y0 l u i).indices, g n =
          progressionWeightedIntervalSum (ccharF β c P S b θ Q) (ccharBlock Y0 l u i) w d a := by
        unfold progressionWeightedIntervalSum
        rw [hg, sum_filter]
      rw [heq]
      have hb := cchar_scale_bound hb0 hb1 hκ0 hκ1 hbb Z hZ₀ hZ3 b θ Q hQ jstar
        (ccharBlock Y0 l u i) w d a
      rw [hen] at hb
      refine hb.trans ?_
      have hZ0 : 0 < Z := by linarith
      have hpow : Z ^ (-(κ * Θ / 2)) ≤ X ^ (-(c₂ * Θ)) := by
        have h1 : Z ^ (-(κ * Θ / 2)) ≤ Y0 ^ (-(κ * Θ / 2)) :=
          Real.rpow_le_rpow_of_nonpos hY00 hZY (by nlinarith)
        have h2 : Y0 ^ (-(κ * Θ / 2)) = X ^ (-(c₂ * Θ)) := by
          rw [hY0, ← Real.rpow_mul hX0.le, hc₂]; congr 1; ring
        linarith
      have hlogZ : Real.log (2 * Z) ^ 6 ≤ Real.log (2 * X) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) 6
      have hZc : 0 ≤ Z ^ (-(κ * Θ / 2)) := Real.rpow_nonneg hZ0.le _
      calc 204800 * max 1 Cb * Z * Z ^ (-(κ * Θ / 2)) * Real.log (2 * Z) ^ 6
          = K * Z * Z ^ (-(κ * Θ / 2)) * Real.log (2 * Z) ^ 6 := by rw [hK]
        _ ≤ K * Z * X ^ (-(c₂ * Θ)) * Real.log (2 * Z) ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ K * Z * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 :=
            mul_le_mul_of_nonneg_left hlogZ (by positivity)
    have hblocks : ‖∑ i ∈ range Nb, ∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
          (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), g n‖ ≤
        2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hblock).trans ?_)
      have hgeom := cchar_block_geom hY00 hY0X
      have : ∑ i ∈ range Nb, K * (Y0 * 2 ^ i) * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 =
          (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6) := by
        rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
      rw [this]
      calc (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6)
          ≤ (2 * X) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = 2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
    have hpos : 0 ≤ X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by positivity
    calc _ ≤ 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) +
          2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := add_le_add hinit hblocks
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hpos
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by ring

end GelfondSarnak.PisotNumeration
