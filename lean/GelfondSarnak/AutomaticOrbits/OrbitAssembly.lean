import GelfondSarnak.AutomaticOrbits.OrbitInterfaces
import GelfondSarnak.AutomaticOrbits.PrimeGRH
import GelfondSarnak.PisotNumeration.CFPrmPower
import GelfondSarnak.PisotNumeration.CFOrbDensity
import GelfondSarnak.GRH.PolynomialBase

/-!
# Assembly of Corollary `cor:automatic-rate` and Theorem `thm:automatic-orbit`

Paper, proof of Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`:
"Constant `P` is the modulus-one arithmetic estimate, so assume `s ≥ 1`. Normalize
`‖f‖_∞ ≤ 1`. Group dependent bases … For each class choose a shift `0 ≤ b_a ≪ X^s` realizing
the required prefix through `max_{n≤X} P(n) + H` by that lemma … The shifts need not agree."
and "Approximate `f` by taking its value at one representative of each allowed length-`H` word,
with error at most `osc_f(H)`."

* `automaticRate_of_core (hD : OrbitClassDecompStatement) (hCore : OrbitCoreStatement) :
  AutomaticRateStatement`: the class decomposition, small representatives per class
  (`Automata.small_representatives`), the cylinder approximation with the oscillation, and the
  core estimate; the constant case by `a:grh-progression` with modulus one.
* `automaticOrbit_of_rate : AutomaticRateStatement → AutomaticOrbitStatement`: compactness of
  `X_a` and uniform cylinder approximation (`PisotNumeration.cfOrb_cyl_approx`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitAsm

theorem autPres_seq_mem_range (p : AutPres) (n : ℕ) : p.seq n ∈ Set.range p.out := by
  unfold AutPres.seq
  cases p.dir with
  | lowFirst => exact ⟨_, rfl⟩
  | highFirst => exact ⟨_, rfl⟩

/-- The image of a tuple of automatic sequences has finite range. -/
theorem tupleImage_range_finite {t : ℕ} (pres : Fin t → AutPres) (ι : (Fin t → ℂ) → ℂ) :
    (Set.range fun n => ι (tupleSeq pres n)).Finite := by
  have h : (Set.range (tupleSeq pres)).Finite := by
    refine (Set.Finite.pi (t := fun i => Set.range (pres i).out)
      (fun i => Set.finite_range _)).subset ?_
    rintro _ ⟨n, rfl⟩ i _
    exact autPres_seq_mem_range (pres i) n
  refine (h.image ι).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n, rfl⟩, rfl⟩

/-- Paper: Lemma `a:grh-progression` with modulus one for `μ` and `λ`. -/
theorem signed_interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ArithmeticWeight,
      (u = .moebius ∨ u = .liouville) → ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ)‖ ≤ C * X ^ (1 - GRH.progressionExponent) := by
  obtain ⟨C, hC, hest⟩ := GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet
  refine ⟨C, hC, fun X hX u hu m₁ m₂ hm₁ hm₂ => ?_⟩
  have h1 : ((1 : ℕ) : ℝ) ≤ X ^ GRH.progressionExponent := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num [GRH.progressionExponent])
  have h := hest X hX 1 le_rfl h1 0 m₁ m₂ hm₁ hm₂ u (Or.inl hu)
  have hmain : GRH.progressionMainTerm u m₁ m₂ 1 0 = 0 := by
    unfold GRH.progressionMainTerm
    rw [if_neg]
    rintro ⟨rfl, -⟩
    rcases hu with h | h <;> cases h
  have hsum : GRH.progressionSum u m₁ m₂ 1 0 = ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) := by
    unfold GRH.progressionSum
    rw [Finset.filter_true_of_mem (fun n _ => Subsingleton.elim _ _)]
  rw [hmain, sub_zero, hsum] at h
  exact h

theorem omega_nonneg {K : Set (ℕ → ℂ)} {f : (ℕ → ℂ) → ℂ} {ω : ℝ} {H : ℕ}
    (hω : ∀ x ∈ K, ∀ y ∈ K, (∀ j : ℕ, j < H → x j = y j) → ‖f x - f y‖ ≤ ω)
    {x : ℕ → ℂ} (hx : x ∈ K) : 0 ≤ ω :=
  (norm_nonneg _).trans (hω x hx x hx fun _ _ => rfl)

end OrbitAsm

open OrbitAsm

/-- Paper: proof of Corollary `cor:automatic-rate` from the class decomposition and the
growing-cylinder power saving. -/
theorem automaticRate_of_core (hD : OrbitClassDecompStatement) (hCore : OrbitCoreStatement) :
    AutomaticRateStatement := by
  intro a ha P hP hPn
  obtain ⟨t, pres, ι, rfl⟩ := ha
  have hfin := tupleImage_range_finite pres ι
  obtain ⟨CG, hCG, hGRH⟩ := signed_interval_bound
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · -- constant `P`: the modulus-one estimate
    refine ⟨1, GRH.progressionExponent, CG, one_pos,
      by norm_num [GRH.progressionExponent], hCG, ?_⟩
    intro X hX f Mf ω hM hω x hx u hu m₁ m₂ hm₁ hm₂
    have hPc : ∀ n, intEval P n = intEval P 1 := by
      intro n
      unfold intEval
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
    have hω0 := omega_nonneg hω hx
    simp only [hPc]
    rw [← Finset.sum_mul, norm_mul]
    have hfx : ‖f (cfOrbShift (intEval P 1).toNat x)‖ ≤ Mf := hM _ (cfOrb_shift_mem hx _)
    have hS := hGRH X hX u hu m₁ m₂ hm₁ hm₂
    have hX0 : 0 ≤ X := by linarith
    have hpow : 0 ≤ X ^ (1 - GRH.progressionExponent) := Real.rpow_nonneg hX0 _
    calc ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ)‖ * ‖f (cfOrbShift (intEval P 1).toNat x)‖
        ≤ (CG * X ^ (1 - GRH.progressionExponent)) * Mf :=
          mul_le_mul hS hfx (norm_nonneg _) (by positivity)
      _ ≤ CG * Mf * X ^ (1 - GRH.progressionExponent) + X * ω := by
          have : 0 ≤ X * ω := mul_nonneg hX0 hω0
          nlinarith
  · -- `deg P ≥ 1`
    obtain ⟨t', cls, Q, hQ, hind, S, hSf, hSd, M, o, hzero, hrep⟩ := hD t pres
    have hsr : ∀ c, ∃ C : ℕ, ∀ H n : ℕ, 1 ≤ H → ∃ b : ℕ, b ≤ C * H ∧
        ∀ i < H, (M c).lsdOutput (hQ c) (o c) (b + i) =
          (M c).lsdOutput (hQ c) (o c) (n + i) := by
      intro c
      exact (M c).small_representatives (hQ c) (o c) (fun w => by
        rw [(M c).run_append, (M c).run_singleton]
        exact hzero c _)
    choose Csr hCsr using hsr
    obtain ⟨c₁, hc₁, hc₁b⟩ := intEval_toNat_le P
    set Cm : ℕ := ∑ c, Csr c with hCm
    set Cb : ℝ := (Cm : ℝ) * (c₁ + 1) + 1 with hCbdef
    have hCb : 0 < Cb := by positivity
    obtain ⟨κ₀, η, K, hκ₀, hη, hK⟩ := hCore t t' Q hQ hind S M o hzero P hP hdeg hPn Cb hCb
    set κ := min κ₀ 1 with hκdef
    refine ⟨κ, η, max K 0 + 1, lt_min hκ₀ one_pos, hη, by positivity, ?_⟩
    intro X hX f Mf ω hM hω x hx u hu m₁ m₂ hm₁ hm₂
    set a : ℕ → ℂ := fun n => ι (tupleSeq pres n) with ha_def
    have hX0 : 0 < X := by linarith
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hω0 := omega_nonneg hω hx
    have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hM x hx)
    set s := P.natDegree with hs
    set H : ℕ := ⌊X ^ κ⌋₊ with hH
    have hH1 : 1 ≤ H := Nat.le_floor (by
      rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (le_min hκ₀.le zero_le_one))
    have hHκ : (H : ℝ) ≤ X ^ κ := Nat.floor_le (by positivity)
    have hHX : (H : ℝ) ≤ X ^ κ₀ :=
      hHκ.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _))
    have hHs : (H : ℝ) ≤ X ^ s := by
      calc (H : ℝ) ≤ X ^ κ := hHκ
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _)
        _ = X := Real.rpow_one X
        _ ≤ X ^ s := le_self_pow₀ hX1 (by omega)
    set N : ℕ := ⌊c₁ * X ^ s⌋₊ + H with hN
    have hN1 : 1 ≤ N := by omega
    have hNX : (N : ℝ) ≤ (c₁ + 1) * X ^ s := by
      have h1 : (⌊c₁ * X ^ s⌋₊ : ℝ) ≤ c₁ * X ^ s := Nat.floor_le (by positivity)
      push_cast [hN]
      linarith
    obtain ⟨bx, hbx⟩ := cfOrb_prefix hfin hx N
    have hcls : ∀ c, ∃ bc : ℕ, bc ≤ Csr c * N ∧ ∀ i < N,
        (M c).lsdOutput (hQ c) (o c) (bc + i) = (M c).lsdOutput (hQ c) (o c) (bx + i) :=
      fun c => hCsr c N bx hN1
    choose bc hbc1 hbc2 using hcls
    have hbcX : ∀ c, (bc c : ℝ) ≤ Cb * X ^ s := by
      intro c
      have h1 : Csr c ≤ Cm := Finset.single_le_sum (fun c _ => Nat.zero_le (Csr c))
        (Finset.mem_univ c)
      have h2 : (bc c : ℝ) ≤ (Cm : ℝ) * N := by
        have : bc c ≤ Cm * N := (hbc1 c).trans (Nat.mul_le_mul_right _ h1)
        exact_mod_cast this
      have hXs : 0 ≤ X ^ s := by positivity
      calc (bc c : ℝ) ≤ (Cm : ℝ) * N := h2
        _ ≤ (Cm : ℝ) * ((c₁ + 1) * X ^ s) := mul_le_mul_of_nonneg_left hNX (Nat.cast_nonneg _)
        _ ≤ Cb * X ^ s := by rw [hCbdef]; nlinarith
    -- the windows of `x` at the polynomial times
    have hwin : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → ∀ j : ℕ, j < H →
        x ((intEval P n).toNat + j) = ι (fun i =>
          (M (cls i)).lsdOutput (hQ (cls i)) (o (cls i))
            ((intEval P n).toNat + bc (cls i) + j) i) := by
      intro n hn1 hnX j hj
      have hy : (intEval P n).toNat ≤ ⌊c₁ * X ^ s⌋₊ := by
        apply Nat.le_floor
        calc (((intEval P n).toNat : ℕ) : ℝ) ≤ c₁ * (n : ℝ) ^ s := hc₁b n hn1
          _ ≤ c₁ * X ^ s := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hnX s) (by linarith)
      have hlt : (intEval P n).toNat + j < N := by omega
      rw [hbx _ hlt]
      simp only [ha_def]
      congr 1
      funext i
      rw [hrep, ← hbc2 (cls i) _ hlt]
      congr 2
      ring
    by_cases hM0 : Mf = 0
    · -- `f` vanishes on the orbit closure
      have hzero' : ∀ n, f (cfOrbShift (intEval P n).toNat x) = 0 := by
        intro n
        have := hM _ (cfOrb_shift_mem hx (intEval P n).toNat)
        rw [hM0] at this
        exact norm_le_zero_iff.mp this
      simp only [hzero', mul_zero, Finset.sum_const_zero, norm_zero, hM0]
      have : 0 ≤ X * ω := mul_nonneg hX0.le hω0
      simpa using this
    have hMf : 0 < Mf := lt_of_le_of_ne hMf0 (Ne.symm hM0)
    -- the cylinder readout
    set g : (Fin H → ℂ) → ℂ := fun w =>
      if h : ∃ z ∈ cfOrbClosure a, ∀ j : Fin H, z j = w j then f (Classical.choose h) else 0
      with hg
    have hgb : ∀ w, ‖g w‖ ≤ Mf := by
      intro w
      simp only [hg]
      split_ifs with h
      · exact hM _ (Classical.choose_spec h).1
      · simpa using hMf0
    set G : (Fin t' → Fin H → Fin t → ℂ) → ℂ := fun Y =>
      g (fun j => ι (fun i => Y (cls i) j i)) / (Mf : ℂ) with hGdef
    have hMfC : (Mf : ℂ) ≠ 0 := by exact_mod_cast hMf.ne'
    have hGb : ∀ Y, ‖G Y‖ ≤ 1 := by
      intro Y
      simp only [hGdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMf]
      rw [div_le_one hMf]
      exact hgb _
    have hcore := hK X hX H hH1 hHX bc hbcX G hGb u hu m₁ m₂ hm₁ hm₂
    -- the oscillation error at each `n`
    have hosc : ∀ n ∈ Finset.Icc m₁ m₂,
        ‖f (cfOrbShift (intEval P n).toNat x) - (Mf : ℂ) *
          G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j))‖ ≤ ω := by
      intro n hn
      have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.1 hn).1
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans hm₂
      set y := (intEval P n).toNat
      have hGeq : (Mf : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c) (y + bc c + j)) =
          g (fun j : Fin H => x (y + j)) := by
        simp only [hGdef]
        rw [mul_div_cancel₀ _ hMfC]
        congr 1
        funext j
        exact (hwin n hn1 hnX j j.2).symm
      rw [hGeq]
      have hex : ∃ z ∈ cfOrbClosure a, ∀ j : Fin H, z j = x (y + j) :=
        ⟨cfOrbShift y x, cfOrb_shift_mem hx y, fun j => rfl⟩
      have hgz : g (fun j : Fin H => x (y + j)) = f (Classical.choose hex) := by
        simp only [hg]
        rw [dif_pos hex]
      rw [hgz]
      obtain ⟨hzmem, hzeq⟩ := Classical.choose_spec hex
      exact hω _ (cfOrb_shift_mem hx y) _ hzmem (fun j hj => (hzeq ⟨j, hj⟩).symm)
    -- combine
    have hsplit : ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * f (cfOrbShift (intEval P n).toNat x) =
        ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * (f (cfOrbShift (intEval P n).toNat x) -
          (Mf : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c)
            ((intEval P n).toNat + bc c + j))) +
        (Mf : ℂ) * ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
          G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsplit]
    have hu1 : ∀ n, ‖(u.value n : ℂ)‖ ≤ 1 := fun n => GRH.signedWeight_norm_le_one u hu n
    have hE1 : ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * (f (cfOrbShift (intEval P n).toNat x) -
          (Mf : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c)
            ((intEval P n).toNat + bc c + j)))‖ ≤ X * ω := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Icc m₁ m₂, ‖(u.value n : ℂ) * (f (cfOrbShift (intEval P n).toNat x) -
            (Mf : ℂ) * G (fun c j => (M c).lsdOutput (hQ c) (o c)
              ((intEval P n).toNat + bc c + j)))‖
          ≤ ∑ _n ∈ Finset.Icc m₁ m₂, ω := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul]
            calc _ ≤ 1 * ω := mul_le_mul (hu1 n) (hosc n hn) (norm_nonneg _) zero_le_one
              _ = ω := one_mul ω
        _ = ((Finset.Icc m₁ m₂).card : ℝ) * ω := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ X * ω := mul_le_mul_of_nonneg_right (cfprm_card_Icc_le hm₁ hm₂) hω0
    have hE2 : ‖(Mf : ℂ) * ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
          G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + bc c + j))‖ ≤
        (max K 0 + 1) * Mf * X ^ (1 - η) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMf]
      have hpow : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
      calc Mf * _ ≤ Mf * (K * X ^ (1 - η)) := mul_le_mul_of_nonneg_left hcore hMf0
        _ ≤ Mf * ((max K 0 + 1) * X ^ (1 - η)) := by
            apply mul_le_mul_of_nonneg_left _ hMf0
            apply mul_le_mul_of_nonneg_right _ hpow
            linarith [le_max_left K 0]
        _ = (max K 0 + 1) * Mf * X ^ (1 - η) := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ X * ω + (max K 0 + 1) * Mf * X ^ (1 - η) := add_le_add hE1 hE2
      _ = (max K 0 + 1) * Mf * X ^ (1 - η) + X * ω := by ring

/-- Paper: Theorem `thm:automatic-orbit` from Corollary `cor:automatic-rate`
(compactness of `X_a`, uniform cylinder approximation of continuous observables). -/
theorem automaticOrbit_of_rate (hR : AutomaticRateStatement) : AutomaticOrbitStatement := by
  intro a ha P hP hPn u hu F hF ε hε
  obtain ⟨w, hw, rfl⟩ := hu
  have hfin : (Set.range a).Finite := by
    obtain ⟨t, pres, ι, rfl⟩ := ha
    exact tupleImage_range_finite pres ι
  obtain ⟨B, hB⟩ := (cfOrb_isCompact hfin).exists_bound_of_continuousOn hF
  set B' := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBB' : ∀ x ∈ cfOrbClosure a, ‖F x‖ ≤ B' := fun x hx => (hB x hx).trans (le_max_left _ _)
  obtain ⟨H, Φ, -, hΦ⟩ := cfOrb_cyl_approx hfin hF hBB' hB'pos.le (by positivity : 0 < ε / 4)
  obtain ⟨κ, η, C, hκ, hη, hC, hrate⟩ := hR a ha P hP hPn
  set X₀ : ℝ := max (max 2 (((H : ℝ) + 1) ^ (1 / κ))) ((2 * C * B' / ε) ^ (1 / η)) with hX₀
  refine ⟨X₀, fun X hX x hx m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX0 : 0 < X := by linarith
  -- the window length `⌊X^κ⌋ ≥ H`
  have hHX : H ≤ ⌊X ^ κ⌋₊ := by
    apply Nat.le_floor
    have h1 : ((H : ℝ) + 1) ^ (1 / κ) ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    calc (H : ℝ) ≤ (H : ℝ) + 1 := by linarith
      _ = (((H : ℝ) + 1) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
      _ ≤ X ^ κ := Real.rpow_le_rpow (by positivity) h1 hκ.le
  -- the oscillation bound
  have hosc : ∀ x ∈ cfOrbClosure a, ∀ y ∈ cfOrbClosure a,
      (∀ j : ℕ, j < ⌊X ^ κ⌋₊ → x j = y j) → ‖F x - F y‖ ≤ ε / 2 := by
    intro x hx y hy hxy
    have hcyl : cfOrbCyl Φ x = cfOrbCyl Φ y := by
      unfold cfOrbCyl
      congr 1
      funext j
      exact hxy j (lt_of_lt_of_le j.2 hHX)
    calc ‖F x - F y‖ = ‖(F x - cfOrbCyl Φ x) - (F y - cfOrbCyl Φ y)‖ := by rw [hcyl]; ring_nf
      _ ≤ ‖F x - cfOrbCyl Φ x‖ + ‖F y - cfOrbCyl Φ y‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hΦ x hx) (hΦ y hy)
      _ = ε / 2 := by ring
  have h := hrate X hX2 F B' (ε / 2) hBB' hosc x hx w hw m₁ m₂ hm₁ hm₂
  -- the power term
  have hpow : C * B' * X ^ (1 - η) ≤ ε / 2 * X := by
    have h1 : (2 * C * B' / ε) ^ (1 / η) ≤ X := (le_max_right _ _).trans hX
    have h2 : X ^ (-η) ≤ ε / (2 * C * B') := by
      have hpos : 0 < 2 * C * B' / ε := by positivity
      calc X ^ (-η) ≤ ((2 * C * B' / ε) ^ (1 / η)) ^ (-η) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        _ = (2 * C * B' / ε)⁻¹ := by
            rw [← Real.rpow_mul hpos.le, show 1 / η * -η = -1 by field_simp, Real.rpow_neg_one]
        _ = ε / (2 * C * B') := by rw [inv_div]
    have h3 : X ^ (1 - η) = X * X ^ (-η) := by
      rw [show 1 - η = 1 + -η by ring, Real.rpow_add hX0, Real.rpow_one]
    rw [h3]
    have hCB : 0 < C * B' := by positivity
    calc C * B' * (X * X ^ (-η)) = X * (C * B' * X ^ (-η)) := by ring
      _ ≤ X * (C * B' * (ε / (2 * C * B'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCB.le) hX0.le
      _ = ε / 2 * X := by field_simp
  calc ‖∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) * F (cfOrbShift (intEval P n).toNat x)‖
      ≤ C * B' * X ^ (1 - η) + X * (ε / 2) := h
    _ ≤ ε / 2 * X + X * (ε / 2) := by linarith
    _ = ε * X := by ring

end GelfondSarnak.AutomaticOrbits
