import GelfondSarnak.PisotNumeration.CFOrbSmooth
import GelfondSarnak.PisotNumeration.CFOrbParam
import GelfondSarnak.PisotNumeration.CTermEquid

/-!
# The twisted class estimate of the smoothing

Paper, proof of Theorem `c:finite-state-orbit`: "For `μ, λ`, smooth the table at `H ≍ X^ε`.
Each mode, including constants, is a real polynomial twist on an interval and a progression, so
Theorem `a:polynomial-twist` gives `O(X^{1−η_*})`."

On one residue class `n ≡ r (mod T)` of an interval, intersected with a progression cut, a
function `f` of the common-torus parameter `t(n)` (bounded by one, constant off `H^C`
hyperplanes) against the twisted weight `u(n)e(Q₀(n))` is bounded by the smoothing error
`O(H^{−6C})` times the class length plus `H^{E}X^{1−c₀}` (log factors): the twisted modes
`u(n)e(Q₀(n) + k·t(n))` are polynomial twists on a progression (the class and the cut combine
into one progression modulo `lcm(q, T)`), the constant mode is the twisted sum itself, and the
unit modes of the Fejér majorant are those of Lemma `c:table-modes` (`cterm_class_mode`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets Finset MeasureTheory
open scoped ComplexConjugate

/-! ### Progressions -/

/-- A residue class modulo `q` and one modulo `T`, if they meet in `n₀`, form the residue class
of `n₀` modulo `lcm(q, T)`. -/
theorem cfOrb_lcm_filter {lo up q T r n₀ : ℕ} {a : ZMod q}
    (hn₀ : n₀ ∈ ((Icc lo up).filter (fun n : ℕ => (n : ZMod q) = a)).filter
      (fun n => n % T = r)) :
    ((Icc lo up).filter (fun n : ℕ => (n : ZMod q) = a)).filter (fun n => n % T = r) =
      (Icc lo up).filter (fun n : ℕ => (n : ZMod (Nat.lcm q T)) = (n₀ : ZMod (Nat.lcm q T))) := by
  simp only [mem_filter] at hn₀
  obtain ⟨⟨_, ha⟩, hr⟩ := hn₀
  ext n
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff]
  constructor
  · rintro ⟨⟨hn, hna⟩, hnr⟩
    refine ⟨hn, Nat.mod_lcm ?_ ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff, hna, ha]
    · show n % T = n₀ % T
      rw [hnr, hr]
  · rintro ⟨hn, hmod⟩
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · rw [← ha]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.of_dvd (Nat.dvd_lcm_left q T) hmod)
    · have : n % T = n₀ % T := Nat.ModEq.of_dvd (Nat.dvd_lcm_right q T) hmod
      rw [this, hr]

/-- Paper: a:polynomial-twist, on the intersection of a progression and a residue class. -/
theorem cfOrb_prog_bound (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ K → ∀ (lo up q : ℕ) (a : ZMod q) (T r : ℕ), 1 ≤ q →
        0 < T → 1 ≤ lo → (up : ℝ) ≤ X →
        ‖∑ n ∈ ((Icc lo up).filter (fun n : ℕ => (n : ZMod q) = a)).filter
            (fun n => n % T = r), (u.value n : ℂ) * eR (Q.eval (n : ℝ))‖ ≤
          C * X ^ (1 - GRH.polynomialExponent K) := by
  classical
  obtain ⟨C, hC, hest⟩ := GRH.grh_polynomialTwistEstimate_all_degrees hGRH K
  refine ⟨C, hC, fun X hX u hu Q hQ lo up q a T r hq hT hlo hup => ?_⟩
  have hexp : 0 ≤ 1 - GRH.polynomialExponent K := by
    linarith [GRH.polynomialExponent_lt_half K]
  have hX0 : 0 ≤ X := by linarith
  by_cases hne : (((Icc lo up).filter (fun n : ℕ => (n : ZMod q) = a)).filter
      (fun n => n % T = r)).Nonempty
  · obtain ⟨n₀, hn₀⟩ := hne
    rw [cfOrb_lcm_filter hn₀]
    have hN : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    have hupN : up ≤ ⌊X⌋₊ := Nat.le_floor hup
    have hL : 1 ≤ Nat.lcm q T := Nat.one_le_iff_ne_zero.2 (Nat.lcm_ne_zero (by omega) (by omega))
    have h := hest ⌊X⌋₊ hN Q hQ (Nat.lcm q T) hL (n₀ : ZMod (Nat.lcm q T)) lo up hlo hupN u hu
    unfold GRH.polynomialProgressionSum at h
    simp_rw [eR_eq_e]
    convert h.trans ?_ using 2
    have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNX hexp) hC.le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, sum_empty, norm_zero]
    positivity

/-- A residue class of an interval, cut by a progression cut, is a residue class of an
interval intersected with a progression. -/
theorem cfOrb_cut_filter (cut : ProgressionCut) (N lo up T r : ℕ) :
    ((Icc lo up).filter (fun n => n % T = r)).filter (fun n => n ∈ cut.indices N) =
      ((Icc (max lo (max ⌈cut.lower⌉₊ 1)) (min up (min ⌊cut.upper⌋₊ N))).filter
        (fun n : ℕ => (n : ZMod cut.modulus) = (cut.residue : ZMod cut.modulus))).filter
          (fun n => n % T = r) := by
  classical
  ext n
  simp only [ProgressionCut.indices, mem_filter, mem_Icc, max_le_iff, le_min_iff, Nat.ceil_le]
  have hmod : Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue ↔
      (n : ZMod cut.modulus) = (cut.residue : ZMod cut.modulus) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  constructor
  · rintro ⟨⟨⟨hlo, hup⟩, hr⟩, ⟨h1, hN⟩, hl, hu, hm⟩
    have hn0 : n ≠ 0 := by omega
    exact ⟨⟨⟨⟨hlo, hl, h1⟩, hup, (Nat.le_floor_iff' hn0).2 hu, hN⟩, hmod.1 hm⟩, hr⟩
  · rintro ⟨⟨⟨⟨hlo, hl, h1⟩, hup, hu, hN⟩, hm⟩, hr⟩
    have hn0 : n ≠ 0 := by omega
    exact ⟨⟨⟨hlo, hup⟩, hr⟩, ⟨h1, hN⟩, hl, (Nat.le_floor_iff' hn0).1 hu, hmod.2 hm⟩

/-! ### Modes of the common-torus parameter -/

theorem cfOrb_eR_eq (t : ℝ) : eR t = ePhase t := rfl

/-- The Haar average of a function bounded by one is bounded by one. -/
theorem cfOrb_haar_norm_le {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖cTermHaar f‖ ≤ 1 := by
  unfold cTermHaar
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cTermCube ι)
    (by rw [cterm_volume_cube]; exact ENNReal.one_lt_top) (fun t _ => hf t)
  rwa [cterm_volume_cube_real, mul_one] at this

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The real polynomial `∑_{l,p} k_{lp} β^{p+1} n^{l+1}/T` of a mode `k` of the parameter. -/
def cfOrbModePoly (β : ℝ) [Fact (IsIntegral ℤ β)] (s T : ℕ)
    (k : Fin s × Fin (dimP β - 1) → ℤ) : Polynomial ℝ :=
  ∑ lp : Fin s × Fin (dimP β - 1),
    Polynomial.C ((k lp : ℝ) * β ^ ((lp.2 : ℕ) + 1) / T) * Polynomial.X ^ ((lp.1 : ℕ) + 1)

theorem cfOrb_modePoly_deg (s T : ℕ) (k : Fin s × Fin (dimP β - 1) → ℤ) :
    (cfOrbModePoly β s T k).natDegree ≤ s :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun lp _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := lp.1.2; omega)

/-- A mode of the parameter `t(n)` is a real polynomial phase. -/
theorem cfOrb_param_phase (s T n : ℕ) (k : Fin s × Fin (dimP β - 1) → ℤ) :
    ePhase (dotR k (cTermParam β s T n)) = ePhase ((cfOrbModePoly β s T k).eval (n : ℝ)) := by
  have h : (cfOrbModePoly β s T k).eval (n : ℝ) = dotR k (cTermParam β s T n) +
      ((∑ lp : Fin s × Fin (dimP β - 1),
        k lp * ⌊β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T⌋ : ℤ) : ℝ) := by
    simp only [cfOrbModePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, dotR, cTermParam, Int.cast_sum, Int.cast_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lp _ => ?_
    unfold Int.fract
    ring
  rw [h, ePhase_add_int]

/-! ### The twisted class estimate -/

open Classical in
/-- Paper, c:finite-state-orbit (proof, smoothing at `H`): on one residue class modulo `T` of
an interval, cut by a progression cut, a table `f` of the common-torus parameter against the
twisted Möbius/Liouville weight is bounded by the smoothing error plus `H^E X^{1−c₀}` (log
factors), by Theorem `a:polynomial-twist` for the twisted modes and Lemma `c:table-modes`
(`cterm_class_mode`) for the unit modes. -/
theorem cfOrb_class_bound (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (s : ℕ) (hs : 1 ≤ s) (hd : 2 ≤ dimP β) (C : ℕ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ (Kc c0 : ℝ) (A EM ET : ℕ), 0 < Kc ∧ 0 < c0 ∧ ∀ (X H : ℝ) (T : ℕ), 2 ≤ X → 2 ≤ H → 0 < T →
      (T : ℝ) * H ^ ET ≤ X ^ (1 / 8 : ℝ) →
      ∀ f : (Fin s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ θ, ‖f θ‖ ≤ 1) → CTermPiecewise f (H ^ C) →
      ∀ (lo up r N : ℕ), 1 ≤ lo → (up : ℝ) ≤ X → (N : ℝ) ≤ X → r < T →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ (cut : ProgressionCut) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
        ‖∑ n ∈ ((Icc lo up).filter (fun n => n % T = r)).filter (fun n => n ∈ cut.indices N),
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * f (cTermParam β s T n)‖ ≤
          2 * cfOrbCH (Fintype.card (Fin s × Fin (dimP β - 1))) * (H ^ (6 * C))⁻¹ *
              (((Icc lo up).filter (fun n => n % T = r)).card : ℝ) +
            H ^ EM * (Kc * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) := by
  obtain ⟨Km, c0u, A, hKm, hc0u, -, hmode⟩ := cterm_class_mode (β := β) s
  obtain ⟨CG, hCG, hprog⟩ := cfOrb_prog_bound hGRH (max k s)
  set m := Fintype.card (Fin s × Fin (dimP β - 1)) with hmdef
  have hm : 1 ≤ m := by
    rw [hmdef, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.one_le_iff_ne_zero.2 (by
      have : 1 ≤ dimP β - 1 := by omega
      positivity)
  set η := GRH.polynomialExponent (max k s) with hηdef
  have hη : 0 < η := GRH.polynomialExponent_pos _
  refine ⟨11 * (Km + CG), min c0u η, A, 2 * m * (20 * C + m + 1),
    (20 * C + m + 1) * (dimP β - 1), by positivity, lt_min hc0u hη, ?_⟩
  intro X H T hX hH hT hTH f hf1 hpw lo up r N hlo hup hN hr u hu cut Q₀ hQ₀
  have hX1 : 1 ≤ X := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ (1 + Real.log (2 * X)) ^ A := one_le_pow₀ (by linarith)
  set KF := cfOrbK H C m with hKF
  have hK1 : H ^ (20 * C + m) ≤ KF := Nat.le_ceil _
  have hK2 : (KF : ℝ) < H ^ (20 * C + m) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hKH, -, -⟩ := cterm_param_bounds hH C m hC hm KF hK1 hK2
  have hKF1 : 1 ≤ KF := by
    have : (1 : ℝ) ≤ H ^ (20 * C + m) := one_le_pow₀ hH1
    exact_mod_cast this.trans hK1
  set c0 := min c0u η with hc0def
  have hXu : X ^ (1 - c0u) ≤ X ^ (1 - c0) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left c0u η])
  have hXη : X ^ (1 - η) ≤ X ^ (1 - c0) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right c0u η])
  have hXc0 : 0 ≤ X ^ (1 - c0) := by positivity
  set M : ℝ := (Km + CG) * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hGM : CG * X ^ (1 - η) ≤ M := by
    have h1 : CG * X ^ (1 - η) ≤ CG * X ^ (1 - c0) := mul_le_mul_of_nonneg_left hXη hCG.le
    have h2 : CG * X ^ (1 - c0) ≤ (Km + CG) * X ^ (1 - c0) :=
      mul_le_mul_of_nonneg_right (by linarith) hXc0
    have h3 : (Km + CG) * X ^ (1 - c0) ≤ M := by
      rw [hMdef]; exact le_mul_of_one_le_right (by positivity) hL1
    linarith
  set I := (Icc lo up).filter (fun n => n % T = r) with hIdef
  set W : ℕ → ℂ := fun n =>
    if n ∈ cut.indices N then (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) else 0 with hWdef
  have hW1 : ∀ n, ‖W n‖ ≤ 1 := by
    intro n
    simp only [hWdef]
    split_ifs
    · rw [norm_mul, cfOrb_eR_eq, norm_ePhase, mul_one]
      exact cfOrb_signed_norm_le hu n
    · simp
  -- progression sums
  have hprogI : ∀ Q : Polynomial ℝ, Q.natDegree ≤ max k s →
      ‖∑ n ∈ I.filter (fun n => n ∈ cut.indices N), (u.value n : ℂ) * eR (Q.eval (n : ℝ))‖ ≤
        CG * X ^ (1 - η) := by
    intro Q hQ
    rw [hIdef, cfOrb_cut_filter]
    refine hprog X hX u hu Q hQ _ _ cut.modulus _ T r cut.modulus_pos hT
      (le_max_of_le_right (le_max_right _ _)) ?_
    exact (Nat.cast_le.2 (min_le_left _ _)).trans hup
  have hsumF : ∀ F : ℕ → ℂ, ∑ n ∈ I, (if n ∈ cut.indices N then F n else 0) =
      ∑ n ∈ I.filter (fun n => n ∈ cut.indices N), F n :=
    fun F => (Finset.sum_filter (s := I) (p := fun n => n ∈ cut.indices N) F).symm
  have hsumW : ∀ g : ℕ → ℂ, ∑ n ∈ I, W n * g n =
      ∑ n ∈ I.filter (fun n => n ∈ cut.indices N), (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g n := by
    intro g
    rw [← hsumF]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hWdef]
    split_ifs <;> simp
  -- modes
  have hTL : (T : ℝ) * (KF : ℝ) ^ (dimP β - 1) ≤ X ^ (1 / 8 : ℝ) := by
    refine le_trans ?_ hTH
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hmodeW : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, W n * ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
    intro j _
    rw [hsumW]
    have e1 : ∀ n : ℕ, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        ePhase (dotR (freqF j) (cTermParam β s T n)) =
        (u.value n : ℂ) * eR ((Q₀ + cfOrbModePoly β s T (freqF j)).eval (n : ℝ)) := by
      intro n
      rw [cfOrb_param_phase, Polynomial.eval_add, cfOrb_eR_eq, cfOrb_eR_eq, ePhase_add, mul_assoc]
    simp_rw [e1]
    refine (hprogI _ ?_).trans hGM
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le_max hQ₀ (cfOrb_modePoly_deg s T (freqF j)))
  have hmodeWc : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, conj (W n) * ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
    intro j _
    have e0 : ∀ n, conj (W n) * ePhase (dotR (freqF j) (cTermParam β s T n)) =
        if n ∈ cut.indices N then (u.value n : ℂ) *
          eR ((-Q₀ + cfOrbModePoly β s T (freqF j)).eval (n : ℝ)) else 0 := by
      intro n
      simp only [hWdef]
      split_ifs
      · rw [map_mul, Complex.conj_ofReal, cfOrb_eR_eq, cfOrb_eR_eq, ePhase_conj,
          cfOrb_param_phase, Polynomial.eval_add, Polynomial.eval_neg, ePhase_add, mul_assoc]
      · simp
    simp_rw [e0]
    rw [hsumF]
    refine (hprogI _ ?_).trans hGM
    refine (Polynomial.natDegree_add_le _ _).trans (max_le_max ?_ (cfOrb_modePoly_deg s T (freqF j)))
    rw [Polynomial.natDegree_neg]; exact hQ₀
  have hmode1 : ∀ j : Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1), freqF j ≠ 0 →
      ‖∑ n ∈ I, (((fun _ : ℕ => (1 : ℝ)) n : ℝ) : ℂ) *
        ePhase (dotR (freqF j) (cTermParam β s T n))‖ ≤ M := by
    intro j hj
    have e0 : ∑ n ∈ I, (((fun _ : ℕ => (1 : ℝ)) n : ℝ) : ℂ) *
        ePhase (dotR (freqF j) (cTermParam β s T n)) =
        ∑ n ∈ (Icc lo up).filter (fun n => n % T = r), ((ArithmeticWeight.unit.value n : ℝ) : ℂ) *
          ePhase (dotR (freqF j) (cTermParam β s T n)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : n ≠ 0 := by
        have := (mem_Icc.1 (mem_filter.1 hn).1).1; omega
      simp [ArithmeticWeight.value, hn1]
    rw [e0]
    refine (hmode X T KF hX hT hKF1 hTL (freqF j) hj (fun i => by
      have := cterm_freqF_abs_le j i; exact_mod_cast this) .unit lo up r hup hr).trans ?_
    have h1 : Km * X ^ (1 - c0u) ≤ (Km + CG) * X ^ (1 - c0) :=
      mul_le_mul (by linarith) hXu (by positivity) (by linarith)
    rw [hMdef]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hcube : ∀ n, cTermParam β s T n ∈ cTermCube (Fin s × Fin (dimP β - 1)) :=
    fun n => cterm_param_mem_cube s T n
  have hsm := cfOrb_class_smooth_complex hH C hC hm hf1 hpw I W (fun _ => 1)
    (fun n => (hW1 n).trans_eq rfl) (cTermParam β s T) hcube hM0 hmodeW hmodeWc hmode1
  rw [hsumW, Finset.sum_const, nsmul_eq_mul, mul_one] at hsm
  have hsW : ∑ n ∈ I, W n = ∑ n ∈ I.filter (fun n => n ∈ cut.indices N),
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) := by
    have := hsumW (fun _ => 1)
    simpa using this
  rw [hsW] at hsm
  have hhaar : ‖cTermHaar f * ∑ n ∈ I.filter (fun n => n ∈ cut.indices N),
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤ CG * X ^ (1 - η) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cfOrb_haar_norm_le hf1)).trans
      (hprogI Q₀ (hQ₀.trans (le_max_left _ _)))
  have hP : (((KF : ℝ) + 1) ^ 2) ^ m ≤ H ^ (2 * m * (20 * C + m + 1)) := by
    calc _ ≤ ((H ^ (20 * C + m + 1)) ^ 2) ^ m :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hKH 2) m
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf
  have hHE : 1 ≤ H ^ (2 * m * (20 * C + m + 1)) := one_le_pow₀ hH1
  have hnorm := norm_sub_norm_le
    (∑ n ∈ I.filter (fun n => n ∈ cut.indices N),
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * f (cTermParam β s T n))
    (cTermHaar f * ∑ n ∈ I.filter (fun n => n ∈ cut.indices N),
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)))
  have e : H ^ (2 * m * (20 * C + m + 1)) *
      (11 * (Km + CG) * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A) =
      11 * (H ^ (2 * m * (20 * C + m + 1)) * M) := by rw [hMdef]; ring
  rw [e]
  have h1 : (((KF : ℝ) + 1) ^ 2) ^ m * M ≤ H ^ (2 * m * (20 * C + m + 1)) * M :=
    mul_le_mul_of_nonneg_right hP hM0
  have h2 : M ≤ H ^ (2 * m * (20 * C + m + 1)) * M := le_mul_of_one_le_left hM0 hHE
  linarith

end GelfondSarnak.PisotNumeration
