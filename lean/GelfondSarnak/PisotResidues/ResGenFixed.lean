import GelfondSarnak.PisotResidues.ResGenClass

/-!
# The resonance formula at fixed width

Paper, proof of Proposition `c:pisot-resonance`: "the same argument at fixed `w` has normalized
upper-limit error `O(H^{−c₄})`". For a reading with the properties (1)–(4) and the common-torus
identity:

* `rf_bad`: the residue count differs from `∑ h(n) f_{n mod T}(t_n)` by at most the weight of the
  inputs `n < n₀` and of the marker failures at the positions `j ∈ S`;
* `rf_fixed`: at fixed `w ≥ w₁`, for the integer (`unit`) and the von Mangoldt weight,
  `|∑_{n ≤ N} h(n) ∏_j 1[…] − N L_w| ≤ (C H^{−c₄} + η)N` for `N ≥ N₀(η)`, where `L_w` is the
  integer resp. prime class average (`resIntLaw`, `resPrimeLaw`), uniformly in the shifts and
  the targets.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Finset Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- The residue count against the table sum: the bad inputs. -/
theorem rf_bad (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hDz : 0 < Rd.Dz)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) {n0 : ℕ}
    (hn0 : ∀ n, n0 ≤ n → 0 ≤ intEval P n) (S : Finset ℕ) {g : ℕ} (hgD : g ∣ Rd.Dz)
    {w : ℕ}
    (hagw : ∀ v : ℕ, Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) →
      Rd.read P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) =
        ((z v : ℤ) : ZMod Rd.Dz))
    {a : Fin (dimP β) → ℤ} {U : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (hrep : ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U) (b : ℕ → ℕ) (tgt : ℕ → ℤ)
    (wt : ArithmeticWeight) (lo up : ℕ) :
    ‖((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up, (wt.value n : ℂ) *
        rgF Rd Cβc a U P S b g tgt w (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))
          (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n)‖ ≤
      ∑ n ∈ (Finset.Icc lo up).filter (fun n => n < n0), |wt.value n| +
        ∑ j ∈ S, ∑ n ∈ (Finset.Icc lo up).filter (fun n => ¬ Rd.succ P.natDegree w
          (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))),
          |wt.value n| := by
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  set fl : ℕ → ℕ → Prop := fun j n => ¬ Rd.succ P.natDegree w
    (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ)) with hfl
  set d : ℕ → ℂ := fun n => ((∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g]
      then (1 : ℝ) else 0) : ℝ) : ℂ) - rgF Rd Cβc a U P S b g tgt w (n % T)
        (cTermParam β P.natDegree T n) with hd
  have hd1 : ∀ n, ‖d n‖ ≤ 1 := by
    intro n
    simp only [hd]
    refine rg_sub_le_one ?_ ?_
    · rw [Finset.prod_boole]
      split_ifs <;> simp
    · unfold rgF
      split_ifs <;> simp
  have hdn : ∀ n, ‖d n‖ ≤ (if n < n0 then (1 : ℝ) else 0) +
      ∑ j ∈ S, (if fl j n then (1 : ℝ) else 0) := by
    intro n
    by_cases hn : n < n0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
      have : 0 ≤ ∑ j ∈ S, (if fl j n then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith [hd1 n]
    · by_cases hf : ∃ j ∈ S, fl j n
      · obtain ⟨j, hj, hfj⟩ := hf
        have h1 : (1 : ℝ) ≤ ∑ j ∈ S, (if fl j n then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if fl j n then (1 : ℝ) else 0 :=
                (ite_eq_left_of_eq_true _ _ (eq_true hfj)).symm
            _ ≤ _ := Finset.single_le_sum (f := fun j => if fl j n then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) hj
        have : 0 ≤ (if n < n0 then (1 : ℝ) else 0) := by positivity
        linarith [hd1 n]
      · push Not at hf
        have hgood : ∀ j ∈ S, Rd.succ P.natDegree w
            (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ)) :=
          fun j hj => by have := hf j hj; simp only [hfl, not_not] at this; exact this
        have h0 : d n = 0 := by
          simp only [hd]
          rw [rg_good Rd z Cβc hDz hpt htor hPint hP1 S hgD hagw hrep b tgt n
            (fun j _ => by have := hn0 (n + j) (by omega); positivity) hgood, sub_self]
        rw [h0, norm_zero]
        have : 0 ≤ (if n < n0 then (1 : ℝ) else 0) := by positivity
        have : 0 ≤ ∑ j ∈ S, (if fl j n then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun j _ => by positivity
        linarith
  have hsum : ((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up,
      (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T) (cTermParam β P.natDegree T n) =
      ∑ n ∈ Finset.Icc lo up, (wt.value n : ℂ) * d n := by
    unfold resCount
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_mul, ← mul_sub]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc lo up, ‖(wt.value n : ℂ) * d n‖ ≤
      ∑ n ∈ Finset.Icc lo up, |wt.value n| * ((if n < n0 then (1 : ℝ) else 0) +
        ∑ j ∈ S, (if fl j n then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hdn n) (abs_nonneg _)
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        · rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp

open Classical in
/-- The three-term split at a general main term `N L`. -/
theorem rf_split (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w : ℕ)
    (hT : 0 < resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) {M : ℝ}
    (hpwF : ∀ u, CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) M)
    (wt : ArithmeticWeight) (lo up : ℕ) (L : ℝ) :
    |resCount z P S b g tgt wt lo up - L| ≤
      ‖((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up, (wt.value n : ℂ) *
        rgF Rd Cβc a U P S b g tgt w (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))
          (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n)‖ +
      ∑ u ∈ Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)),
        ‖∑ n ∈ (Finset.Icc lo up).filter
              (fun n => n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) = u),
            (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u
              (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n) -
          cTermHaar (rgF Rd Cβc a U P S b g tgt w u) * ∑ n ∈ (Finset.Icc lo up).filter
              (fun n => n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) = u),
            (wt.value n : ℂ)‖ +
      |∑ n ∈ Finset.Icc lo up, wt.value n * resClassProb Rd Cβc a U P S b g tgt w
          (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) - L| := by
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hTdef
  set F : ℕ → ℂ := fun n => (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T)
    (cTermParam β P.natDegree T n) with hF
  have hfib := rg_fiber_sum T hT lo up F
  have hfib' : ∑ u ∈ Finset.range T, ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), F n =
      ∑ u ∈ Finset.range T, ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u),
        (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u (cTermParam β P.natDegree T n) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n hn => ?_
    show (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T)
      (cTermParam β P.natDegree T n) = _
    rw [(Finset.mem_filter.1 hn).2]
  have hH : ∀ u, cTermHaar (rgF Rd Cβc a U P S b g tgt w u) =
      ((resClassProb Rd Cβc a U P S b g tgt w u : ℝ) : ℂ) := fun u =>
    rg_F_haar Rd Cβc a U P S b g tgt w u (hpwF u)
  have hprob : ∑ u ∈ Finset.range T, cTermHaar (rgF Rd Cβc a U P S b g tgt w u) *
      ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), (wt.value n : ℂ) =
      ((∑ n ∈ Finset.Icc lo up, wt.value n * resClassProb Rd Cβc a U P S b g tgt w (n % T) :
        ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, rg_fiber_sum T hT lo up]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.1 hn).2]
    push_cast
    ring
  have hcast : (((resCount z P S b g tgt wt lo up - L) : ℝ) : ℂ) =
      (((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up, F n) +
      ∑ u ∈ Finset.range T, (∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u),
          (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u (cTermParam β P.natDegree T n) -
        cTermHaar (rgF Rd Cβc a U P S b g tgt w u) *
          ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), (wt.value n : ℂ)) +
      (((∑ n ∈ Finset.Icc lo up, wt.value n * resClassProb Rd Cβc a U P S b g tgt w (n % T) -
        L) : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, ← hfib', ← hfib, hprob]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_sum_le _ _))) ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

open Classical in
/-- Both parts of `ResFailure` for `P(· + j)`. -/
theorem rf_fail_shift {Rd : ResReading β} (hfail : ResFailure Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (j : ℕ) :
    ∃ c₄ Cf : ℝ, 0 < c₄ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
      (∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
        ∀ b : ℕ, ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
          (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b : ℤ) : ℝ))).card :
            ℕ) : ℝ) ≤ Cf * X * (β ^ w) ^ (-c₄)) ∧
      (∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℕ,
        ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ Rd.succ P.natDegree w
          (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b : ℤ) : ℝ))),
          ArithmeticFunction.vonMangoldt n ≤ (Cf * (β ^ w) ^ (-c₄) + η) * X) := by
  obtain ⟨c₄, Cf, hc4, w₀, h⟩ := hfail (rgShift P j) (rg_shift_intValued hPint j)
    (by rw [rg_shift_natDegree]; exact hP1) (by rw [rg_shift_leading]; exact hlead)
  refine ⟨c₄, Cf, hc4, w₀, fun w hw => ⟨fun X hX hH b => ?_, fun η hη => ?_⟩⟩
  · have := (h w hw).1 X hX (by rw [rg_shift_natDegree]; exact hH) b
    simp only [rg_shift_natDegree, rg_shift_intEval] at this
    exact this
  · obtain ⟨X₀, hX₀⟩ := (h w hw).2 η hη
    refine ⟨X₀, fun X hX b => ?_⟩
    have := hX₀ X hX b
    simp only [rg_shift_natDegree, rg_shift_intEval] at this
    exact this

omit [Fact (IsIntegral ℤ β)] in
/-- `X ≥ H^{a}` gives `H ≤ X^{1/a}`. -/
theorem rf_root_le {H X a : ℝ} (hH : 0 ≤ H) (ha : 0 < a) (hX : H ^ a ≤ X) :
    H ≤ X ^ ((1 : ℝ) / a) := by
  calc H = (H ^ a) ^ a⁻¹ := (Real.rpow_rpow_inv hH ha.ne').symm
    _ ≤ X ^ a⁻¹ := Real.rpow_le_rpow (by positivity) hX (by positivity)
    _ = X ^ ((1 : ℝ) / a) := by rw [one_div]

omit [Fact (IsIntegral ℤ β)] in
/-- `TC₁N^{1−γ} ≤ ηN/4` once `N ≥ (4TC₁/η)^{1/γ}`. -/
theorem rf_class_small {A η γ N : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hγ : 0 < γ) (hN : 1 ≤ N)
    (hNY : (4 * A / η) ^ (1 / γ) ≤ N) : A * N ^ (1 - γ) ≤ η / 4 * N := by
  have hN0 : 0 < N := by linarith
  have h1 : 4 * A / η ≤ N ^ γ := by
    calc 4 * A / η = ((4 * A / η) ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
      _ ≤ N ^ γ := Real.rpow_le_rpow (by positivity) hNY hγ.le
  have h2 : N ^ (1 - γ) * N ^ γ = N := by
    rw [← Real.rpow_add hN0]; simp
  have h3 : A ≤ η / 4 * N ^ γ := by
    rw [div_le_iff₀ hη] at h1
    nlinarith
  calc A * N ^ (1 - γ) ≤ η / 4 * N ^ γ * N ^ (1 - γ) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = η / 4 * N := by rw [mul_assoc, mul_comm (N ^ γ), h2]

set_option maxHeartbeats 3000000 in
open Classical in
/-- Paper: c:pisot-resonance, "the same argument at fixed `w` has normalized upper-limit error
`O(H^{−c₄})`", with the class weights replaced by `1/T` (integers) and `1_{(u,T)=1}/φ(T)`
(von Mangoldt weight). -/
theorem rf_fixed (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hP : IsPisot β)
    (hβZ : ∀ m : ℤ, β ≠ m) (hDz : 0 < Rd.Dz) (hD₀ : 0 < Rd.D₀) (hC : 0 < Cβc)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) (hag : ResAgrees Rd z)
    (hpw : ResPiecewise Rd Cβc) (hfail : ResFailure Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) {g : ℕ} (hgD : g ∣ Rd.Dz) :
    ∃ c₄ Cc : ℝ, 0 < c₄ ∧ 0 ≤ Cc ∧ ∃ w₁ : ℕ, ∀ w : ℕ, w₁ ≤ w → ∀ a U,
      ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U → ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ),
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |resCount z P S b g tgt .unit 1 N - N * resIntLaw Rd Cβc a U P S b g tgt w| ≤
          (Cc * (β ^ w) ^ (-c₄) + η) * N ∧
        |resCount z P S b g tgt .vonMangoldt 1 N - N * resPrimeLaw Rd Cβc a U P S b g tgt w| ≤
          (Cc * (β ^ w) ^ (-c₄) + η) * N := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hpw' : ∀ j, ∃ Cj : ℝ, ∀ w, 1 ≤ w → ∀ a U,
      ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U → ∀ (b : ℕ → ℕ) (u : ℕ),
        CTermPiecewise (fun t => (((Rd.read P.natDegree w
          (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℕ) : ℂ))
          ((β ^ w) ^ Cj) := fun j => by
    obtain ⟨Cj, h⟩ := hpw P hPint hP1 j
    exact ⟨Cj, fun w hw a U hr b u => (h w hw a U hr b u).1⟩
  choose Cpw hCpw using hpw'
  choose c4 Cf hc4 wf hwf using rf_fail_shift hfail hPint hP1 hlead
  obtain ⟨wa, hwa⟩ := hag P.natDegree
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  obtain ⟨CT, hCT⟩ := rg_T_bound hP P.natDegree Rd.D₀ Cβc hD₀ hC
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (S.card : ℝ) hβ
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt (2 : ℝ) hβ
  set Cm : ℝ := ∑ j ∈ S, |Cpw j| with hCm
  set Cn : ℕ := CT + ⌈Cm⌉₊ + k0 + 1 with hCn
  have hCn1 : 1 ≤ Cn := by omega
  obtain ⟨C', η₀, εT, K, -, -, -, -, hTM2⟩ :=
    cTermTableModes_holds β hP hβZ P.natDegree hP1 Cn hCn1
  obtain ⟨cm, hcm, hcm1, hcmS⟩ := rg_exists_min S c4 (fun j _ => hc4 j)
  obtain ⟨C₁, hC₁, hcls⟩ := rgc_mangoldt_class
  obtain ⟨Cp, hCp, hpsi⟩ := rgc_psi_le
  set Cfs : ℝ := ∑ j ∈ S, |Cf j| with hCfs
  have hCfs0 : 0 ≤ Cfs := Finset.sum_nonneg fun j _ => abs_nonneg _
  set c₄ : ℝ := min cm (6 * Cn) with hc₄
  have hc₄0 : 0 < c₄ := lt_min hcm (by positivity)
  refine ⟨c₄, Cfs + max K 0, hc₄0, by have := le_max_right K 0; positivity,
    wa + ∑ j ∈ S, wf j + w₂ + 1, fun w hw a U hrep b tgt η hη => ?_⟩
  have hw1 : 1 ≤ w := by omega
  have hwa' : wa ≤ w := by omega
  have hwf' : ∀ j ∈ S, wf j ≤ w := fun j hj => by
    have := Finset.single_le_sum (f := wf) (fun _ _ => Nat.zero_le _) hj
    omega
  have hw₂' : w₂ ≤ w := by omega
  set H : ℝ := β ^ w with hH
  have hH1 : 1 ≤ H := one_le_pow₀ hβ.le
  have hH0 : 0 < H := by linarith
  have hH2 : 2 ≤ H := hw₂.le.trans (pow_le_pow_right₀ hβ.le hw₂')
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  have hT0 : 0 < T := by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.mul_pos hC hD₀) (pow_pos hN _))
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT0
  have hTle : (T : ℝ) ≤ H ^ Cn := (hCT w hw1).trans (pow_le_pow_right₀ hH1 (by omega))
  have hNle : (S.card : ℝ) * H ^ Cm ≤ H ^ Cn := by
    have h1 : H ^ Cm ≤ H ^ ⌈Cm⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    have h2 : (S.card : ℝ) ≤ H ^ k0 := hk0.le.trans (by
      rw [hH, ← pow_mul]
      exact pow_le_pow_right₀ hβ.le (Nat.le_mul_of_pos_left k0 hw1))
    calc (S.card : ℝ) * H ^ Cm ≤ H ^ k0 * H ^ ⌈Cm⌉₊ :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = H ^ (k0 + ⌈Cm⌉₊) := (pow_add _ _ _).symm
      _ ≤ H ^ Cn := pow_le_pow_right₀ hH1 (by omega)
  have hpwF : ∀ u, CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) (H ^ Cn) := fun u =>
    rg_pw_mono (rg_F_piecewise Rd Cβc a U P S b g tgt w u (N := H ^ Cm) (fun j hj =>
      rg_pw_mono (hCpw j w hw1 a U hrep b u) (Real.rpow_le_rpow_of_exponent_le hH1
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cpw j|)
          (fun _ _ => abs_nonneg _) hj))))) hNle
  have hprob : ∀ u, |resClassProb Rd Cβc a U P S b g tgt w u| ≤ 1 := fun u => by
    obtain ⟨h0, h1⟩ := rg_classProb_le Rd Cβc a U P S b g tgt w u
    rw [abs_of_nonneg h0]; exact h1
  have hHc : ∀ c : ℝ, c₄ ≤ c → H ^ (-c) ≤ H ^ (-c₄) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hK6 : K * H ^ (-(6 * Cn : ℝ)) ≤ max K 0 * H ^ (-c₄) := by
    have h1 : H ^ (-(6 * Cn : ℝ)) ≤ H ^ (-c₄) := hHc _ (min_le_right _ _)
    have h2 : K ≤ max K 0 := le_max_left _ _
    have h3 : 0 ≤ H ^ (-(6 * Cn : ℝ)) := by positivity
    have h4 : 0 ≤ max K 0 := le_max_right _ _
    nlinarith
  -- thresholds
  obtain ⟨X₀, hX₀⟩ := hTM2 H hH2 T hT0 hTle (η / 4) (by positivity)
  set η' : ℝ := η / (4 * (S.card + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hXj : ∀ j ∈ S, ∃ Xj : ℝ, ∀ X : ℝ, Xj ≤ X → ∀ b' : ℕ,
      ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b' : ℤ) : ℝ))),
        ArithmeticFunction.vonMangoldt n ≤ (Cf j * H ^ (-c4 j) + η') * X := fun j hj =>
    (hwf j w (hwf' j hj)).2 η' hη'0
  choose! Xj hXjb using hXj
  set XF : ℝ := ∑ j ∈ S, |Xj j| with hXF
  set A100 : ℝ := 100 * ((cTermA3 β P.natDegree : ℝ) + 1) with hA100
  have hA1000 : 0 < A100 := by positivity
  set Y : ℝ := (4 * (T * C₁) / η) ^ (1 / GRH.progressionExponent) with hY
  set B : ℝ := max (max (max X₀ (H ^ A100)) (max XF Y))
    (max (max (4 * n0 / η) (8 * T / η)) (max (4 * Cp * n0 / η) 2)) with hB
  refine ⟨⌈B⌉₊, fun N hN => ?_⟩
  have hNB : B ≤ N := (Nat.le_ceil B).trans (by exact_mod_cast hN)
  have hNX₀ : X₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hNB)
  have hNA : H ^ A100 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hNB)
  have hNXF : XF ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hNB)
  have hNY : Y ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hNB)
  have hNn0 : 4 * n0 / η ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hNB)
  have hNT : 8 * T / η ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hNB)
  have hNCp : 4 * Cp * n0 / η ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hNB)
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hNB)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2' : 2 ≤ N := by exact_mod_cast hN2
  have hHN : H ≤ (N : ℝ) ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) :=
    rf_root_le hH0.le hA1000 hNA
  have hNj : ∀ j ∈ S, Xj j ≤ N := fun j hj =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Xj j|)
      (fun _ _ => abs_nonneg _) hj)).trans hNXF
  have hsubF : ∀ j : ℕ, (Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))) ⊆
      (Finset.Icc 1 ⌊2 * (N : ℝ)⌋₊).filter (fun n => ¬ Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))) := by
    intro j
    refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.le_floor ?_))
    linarith
  -- the table term
  have htab : ∀ wt : ArithmeticWeight, ∑ u ∈ Finset.range T,
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % T = u),
          (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u (cTermParam β P.natDegree T n) -
        cTermHaar (rgF Rd Cβc a U P S b g tgt w u) * ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n => n % T = u), (wt.value n : ℂ)‖ ≤ (K * H ^ (-(6 * Cn : ℝ)) + η / 4) * N :=
    fun wt => hX₀ N hNX₀ (rgF Rd Cβc a U P S b g tgt w)
      (fun u θ => rg_F_norm Rd Cβc a U P S b g tgt w u θ) (fun u _ => hpwF u) wt 1 N le_rfl
      le_rfl
  -- the failure counts
  have hcardj : ∀ j ∈ S, ((((Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ)))).card :
        ℕ) : ℝ) ≤ |Cf j| * N * H ^ (-c₄) := by
    intro j hj
    have h1 := (hwf j w (hwf' j hj)).1 N hN1 hHN (b j)
    have h2 : ((((Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ)))).card :
          ℕ) : ℝ) ≤ Cf j * N * H ^ (-c4 j) :=
      le_trans (by exact_mod_cast Finset.card_le_card (hsubF j)) h1
    have h3 : H ^ (-c4 j) ≤ H ^ (-c₄) := hHc _ ((min_le_left _ _).trans (hcmS j hj))
    have h4 : 0 ≤ (N : ℝ) * H ^ (-c4 j) := by positivity
    calc _ ≤ Cf j * N * H ^ (-c4 j) := h2
      _ ≤ |Cf j| * N * H ^ (-c4 j) := by
          have := le_abs_self (Cf j); nlinarith
      _ ≤ |Cf j| * N * H ^ (-c₄) := by gcongr
  have hsumC : ∑ j ∈ S, |Cf j| * N * H ^ (-c₄) = Cfs * N * H ^ (-c₄) := by
    rw [hCfs, Finset.sum_mul, Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · -- integers
    have hspl := rf_split Rd z Cβc a U P S b g tgt w hT0 hpwF .unit 1 N
      (N * resIntLaw Rd Cβc a U P S b g tgt w)
    have hbad := rf_bad Rd z Cβc hDz hpt htor hPint hP1 hn0 S hgD (hwa w hwa') hrep b tgt
      .unit 1 N
    have hu1 : ∀ n ∈ Finset.Icc 1 N, |ArithmeticWeight.unit.value n| = 1 := by
      intro n hn
      have : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      simp [ArithmeticWeight.value, this]
    have hb1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n < n0),
        |ArithmeticWeight.unit.value n| ≤ n0 := by
      calc _ = ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => n < n0), (1 : ℝ) :=
            Finset.sum_congr rfl fun n hn => hu1 n (Finset.mem_filter.1 hn).1
        _ = (((Finset.Icc 1 N).filter (fun n => n < n0)).card : ℝ) := by simp
        _ ≤ n0 := by
            have : ((Finset.Icc 1 N).filter (fun n => n < n0)).card ≤ n0 := by
              calc _ ≤ (Finset.range n0).card := Finset.card_le_card fun n hn => by
                    rw [Finset.mem_range]; exact (Finset.mem_filter.1 hn).2
                _ = n0 := Finset.card_range n0
            exact_mod_cast this
    have hb2 : ∀ j ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))),
        |ArithmeticWeight.unit.value n| ≤ |Cf j| * N * H ^ (-c₄) := by
      intro j hj
      calc _ = ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
            (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
              ((intEval P (n + j) + b j : ℤ) : ℝ))), (1 : ℝ) :=
            Finset.sum_congr rfl fun n hn => hu1 n (Finset.mem_filter.1 hn).1
        _ = _ := by simp
        _ ≤ _ := hcardj j hj
    have hcl : |∑ n ∈ Finset.Icc 1 N, ArithmeticWeight.unit.value n *
        resClassProb Rd Cβc a U P S b g tgt w (n % T) -
        N * resIntLaw Rd Cβc a U P S b g tgt w| ≤ 2 * T := by
      have e : ∑ n ∈ Finset.Icc 1 N, ArithmeticWeight.unit.value n *
          resClassProb Rd Cβc a U P S b g tgt w (n % T) =
          ∑ n ∈ Finset.Icc 1 N, resClassProb Rd Cβc a U P S b g tgt w (n % T) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        simp [ArithmeticWeight.value, this]
      rw [e]
      exact rgc_unit_class hT0 _ hprob N
    have hT8 : 2 * (T : ℝ) ≤ η / 4 * N := by
      rw [div_le_iff₀ hη] at hNT; nlinarith
    have hn08 : (n0 : ℝ) ≤ η / 4 * N := by
      rw [div_le_iff₀ hη] at hNn0; nlinarith
    have hbadS := Finset.sum_le_sum hb2
    rw [hsumC] at hbadS
    have htab' := htab .unit
    calc _ ≤ _ := hspl
      _ ≤ (n0 + Cfs * N * H ^ (-c₄)) + (K * H ^ (-(6 * Cn : ℝ)) + η / 4) * N + 2 * T := by
          gcongr
          exact hbad.trans (add_le_add hb1 hbadS)
      _ ≤ ((Cfs + max K 0) * H ^ (-c₄) + η) * N := by nlinarith
  · -- the von Mangoldt weight
    have hspl := rf_split Rd z Cβc a U P S b g tgt w hT0 hpwF .vonMangoldt 1 N
      (N * resPrimeLaw Rd Cβc a U P S b g tgt w)
    have hbad := rf_bad Rd z Cβc hDz hpt htor hPint hP1 hn0 S hgD (hwa w hwa') hrep b tgt
      .vonMangoldt 1 N
    have hΛ : ∀ n, |ArithmeticWeight.vonMangoldt.value n| = ArithmeticFunction.vonMangoldt n :=
      fun n => abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
    have hb1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n < n0),
        |ArithmeticWeight.vonMangoldt.value n| ≤ Cp * n0 := by
      simp only [hΛ]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 n0, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
              rw [Finset.mem_filter, Finset.mem_Icc] at hn
              rw [Finset.mem_Icc]; omega) fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Cp * n0 := hpsi n0
    have hb2 : ∀ j ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))),
        |ArithmeticWeight.vonMangoldt.value n| ≤ |Cf j| * N * H ^ (-c₄) + η' * N := by
      intro j hj
      simp only [hΛ]
      have h1 := hXjb j hj N (hNj j hj) (b j)
      have h3 : H ^ (-c4 j) ≤ H ^ (-c₄) := hHc _ ((min_le_left _ _).trans (hcmS j hj))
      have h4 : 0 ≤ (N : ℝ) * H ^ (-c4 j) := by positivity
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊2 * (N : ℝ)⌋₊).filter (fun n => ¬ Rd.succ P.natDegree w
            (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))),
            ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsubF j)
              fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ (Cf j * H ^ (-c4 j) + η') * N := h1
        _ ≤ |Cf j| * N * H ^ (-c₄) + η' * N := by
            have := le_abs_self (Cf j)
            have h5 : |Cf j| * N * H ^ (-c4 j) ≤ |Cf j| * N * H ^ (-c₄) := by gcongr
            nlinarith
    have hcl : |∑ n ∈ Finset.Icc 1 N, ArithmeticWeight.vonMangoldt.value n *
        resClassProb Rd Cβc a U P S b g tgt w (n % T) -
        N * resPrimeLaw Rd Cβc a U P S b g tgt w| ≤ η / 4 * N := by
      have h := hcls T hT0 _ hprob N hN2'
      refine le_trans h ?_
      have := rf_class_small (A := T * C₁) (by positivity) hη GRH.progressionExponent_pos hN1 hNY
      linarith
    have hn08 : Cp * n0 ≤ η / 4 * N := by
      rw [div_le_iff₀ hη] at hNCp; nlinarith
    have hbadS := Finset.sum_le_sum hb2
    rw [Finset.sum_add_distrib, hsumC, Finset.sum_const, nsmul_eq_mul] at hbadS
    have hSη : (S.card : ℝ) * (η' * N) ≤ η / 4 * N := by
      have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have e : (S.card : ℝ) * η' = η / 4 * (S.card / (S.card + 1)) := by
        rw [hη']; field_simp
      have h1 : (S.card : ℝ) / (S.card + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (S.card : ℝ) * (η' * N) = η / 4 * (S.card / (S.card + 1)) * N := by
            rw [← mul_assoc, e]
        _ ≤ η / 4 * 1 * N := by gcongr
        _ = η / 4 * N := by ring
    have htab' := htab .vonMangoldt
    calc _ ≤ _ := hspl
      _ ≤ (Cp * n0 + (Cfs * N * H ^ (-c₄) + S.card * (η' * N))) +
          (K * H ^ (-(6 * Cn : ℝ)) + η / 4) * N + η / 4 * N := by
          gcongr
          exact hbad.trans (add_le_add hb1 hbadS)
      _ ≤ ((Cfs + max K 0) * H ^ (-c₄) + η) * N := by nlinarith

end GelfondSarnak.PisotResidues
