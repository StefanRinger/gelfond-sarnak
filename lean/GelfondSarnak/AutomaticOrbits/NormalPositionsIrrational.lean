import GelfondSarnak.AutomaticOrbits.NormalPositionsRational
import GelfondSarnak.PisotNumeration.CAperHigh
import GelfondSarnak.Power.OriginalFiniteFourier

/-!
# Positions for polynomials with an irrational nonconstant coefficient

Paper: proof of `b:automatic-normality`, necessity: "For an irrational nonconstant
coefficient, clear the higher rational coefficients on progressions. The highest remaining
irrational coefficient is fixed when the starting point varies, so Weyl's bound, uniform in lower
coefficients, gives density `1/R` in `j`, uniformly in the start as `l → ∞`."

* `NormalUnifSmall f`: interval sums of `f` are `≤ ε L` for all `L ≥ L₀(ε)`, uniformly in the
  start. For a polynomial phase with irrational top coefficient this is
  `PisotNumeration.caperW_mean_small` (`a:weyl`, qualitative form).
* `normal_unifSmall_of_residues`, `normal_unifSmall_high`: the residue split removing the higher
  rational coefficients (as in `PisotNumeration.caperH_negl_high`, now uniform in the start).
* `normal_irrational_hits`: by the Fourier arc count `PowerTransfer.original_finite_arc_discrepancy`
  every start `n` has at least `l/(2R)` positions `j < l` with `⌊P(n+j)⌋ ≡ c (mod R)`.

Main result: `normPositionsIrrational_holds : NormPositionsIrrationalStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology Polynomial
open GelfondSarnak.Targets
open scoped BigOperators

/-- Interval sums `≤ ε L` for all `L ≥ L₀(ε)`, uniformly in the start. -/
def NormalUnifSmall (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ A : ℕ,
    ‖∑ m ∈ Finset.range L, f (A + m)‖ ≤ ε * L

/-- Paper: `a:weyl` (qualitative form, via `PisotNumeration.caperW_mean_small`). -/
theorem normal_unifSmall_poly (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) (hP : P.natDegree ≤ k)
    (hirr : Irrational (P.coeff k)) : NormalUnifSmall (fun m => e (P.eval (m : ℝ))) := by
  intro ε hε
  obtain ⟨L₀, hL₀1, hL₀⟩ := PisotNumeration.caperW_mean_small P hk hP hirr hε
  refine ⟨L₀, fun L hL A => ?_⟩
  have hm := hL₀ L hL A
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsum : ∑ m ∈ Finset.range L, e (P.eval (((A + m : ℕ) : ℝ))) =
      intervalSum (A : ℤ) L (fun z => e (P.eval (z : ℝ))) := by
    unfold intervalSum
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; rfl
  show ‖∑ m ∈ Finset.range L, e (P.eval (((A + m : ℕ) : ℝ)))‖ ≤ ε * L
  rw [hsum]
  rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hL0] at hm
  linarith

theorem normal_unifSmall_const_mul {f : ℕ → ℂ} (hf : NormalUnifSmall f) (c : ℂ)
    (hc : ‖c‖ ≤ 1) : NormalUnifSmall (fun m => c * f m) := by
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := hf ε hε
  refine ⟨L₀, fun L hL A => ?_⟩
  rw [← Finset.mul_sum, norm_mul]
  have h := hL₀ L hL A
  have h0 : 0 ≤ ‖∑ m ∈ Finset.range L, f (A + m)‖ := norm_nonneg _
  nlinarith [norm_nonneg c]

theorem normal_unifSmall_congr {f g : ℕ → ℂ} (hf : NormalUnifSmall f) (h : ∀ m, f m = g m) :
    NormalUnifSmall g := by
  have : f = g := funext h
  rwa [← this]

/-- Regrouping a range of length `D L` into `L` blocks of length `D`. -/
theorem normal_sum_range_mul (g : ℕ → ℂ) (D L : ℕ) :
    ∑ m ∈ Finset.range (D * L), g m =
      ∑ k ∈ Finset.range L, ∑ s ∈ Finset.range D, g (D * k + s) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem normal_norm_sum_range_le {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1) (A n : ℕ) :
    ‖∑ m ∈ Finset.range n, f (A + m)‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ m ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun m _ => hf _
    _ = n := by simp

/-- Splitting into residue classes modulo `D`, uniformly in the start. -/
theorem normal_unifSmall_of_residues {f : ℕ → ℂ} {D : ℕ} (hD : 0 < D) (hf : ∀ m, ‖f m‖ ≤ 1)
    (h : ∀ s < D, NormalUnifSmall (fun k => f (D * k + s))) : NormalUnifSmall f := by
  intro ε hε
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hres : ∀ s, ∃ L₁ : ℕ, s < D → ∀ L : ℕ, L₁ ≤ L → ∀ A : ℕ,
      ‖∑ m ∈ Finset.range L, f (D * (A + m) + s)‖ ≤ ε / (2 * D) * L := by
    intro s
    by_cases hs : s < D
    · obtain ⟨L₁, hL₁⟩ := h s hs (ε / (2 * D)) (by positivity)
      exact ⟨L₁, fun _ => hL₁⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose L₁ hL₁ using hres
  set L₀' := (Finset.range D).sup L₁ with hL₀'
  refine ⟨D * (L₀' + 2) + ⌈4 * D / ε⌉₊, fun L hL A => ?_⟩
  set a₁ := A / D + 1 with ha₁
  set B := D * a₁ with hB
  have hAB : A < B := by
    rw [hB, ha₁]
    exact Nat.lt_mul_div_succ A hD
  have hBA : B ≤ A + D := by
    rw [hB, ha₁, Nat.mul_succ]
    have := Nat.mul_div_le A D
    omega
  have hLD : D * (L₀' + 2) ≤ L := le_trans (Nat.le_add_right _ _) hL
  have hBL : B ≤ A + L := by nlinarith
  set L' := (A + L - B) / D with hL'
  have hDL' : D * L' ≤ A + L - B := Nat.mul_div_le (A + L - B) D
  set rest := A + L - B - D * L' with hrest
  have hrestlt : rest < D := by
    have := Nat.lt_mul_div_succ (A + L - B) hD
    rw [← hL'] at this
    rw [hrest]; rw [Nat.mul_succ] at this; omega
  have hsplit : L = (B - A) + (D * L' + rest) := by omega
  have hL'ge : L₀' ≤ L' := by
    rw [hL']
    apply (Nat.le_div_iff_mul_le hD).mpr
    obtain ⟨t, ht⟩ : ∃ t, t = L₀' * D := ⟨_, rfl⟩
    have h3 : t + D ≤ L := by
      have : D * (L₀' + 2) = L₀' * D + 2 * D := by ring
      omega
    rw [← ht]
    omega
  have hL'L : (L' : ℝ) ≤ L := by
    have : L' ≤ L := by
      rw [hL']
      exact (Nat.div_le_self _ _).trans (by omega)
    exact_mod_cast this
  have hrange : Finset.range L = Finset.range ((B - A) + (D * L' + rest)) := by rw [← hsplit]
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
  have hfirst := normal_norm_sum_range_le hf A (B - A)
  have hthird := normal_norm_sum_range_le hf (A + ((B - A) + D * L')) rest
  have hmid : ∑ m ∈ Finset.range (D * L'), f (A + ((B - A) + m)) =
      ∑ s ∈ Finset.range D, ∑ k ∈ Finset.range L', f (D * (a₁ + k) + s) := by
    rw [normal_sum_range_mul (fun m => f (A + ((B - A) + m))), Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [hB]; rw [hB] at hAB; ring_nf; omega
  have hmidb : ‖∑ m ∈ Finset.range (D * L'), f (A + ((B - A) + m))‖ ≤ ε / 2 * L := by
    rw [hmid]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ s ∈ Finset.range D, ε / (2 * D) * (L' : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          have hs' := Finset.mem_range.mp hs
          have hle : L₁ s ≤ L' := le_trans (Finset.le_sup hs) hL'ge
          exact hL₁ s hs' L' hle a₁
      _ = ε / 2 * L' := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ ≤ ε / 2 * L := mul_le_mul_of_nonneg_left hL'L (by positivity)
  have hLε : 4 * (D : ℝ) / ε ≤ L := by
    have h1 := Nat.le_ceil (4 * (D : ℝ) / ε)
    have h2 : ((⌈4 * (D : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast le_trans (Nat.le_add_left _ _) hL
    linarith
  have h2D : 2 * (D : ℝ) ≤ ε / 2 * L := by
    rw [div_le_iff₀ hε] at hLε; nlinarith
  have hBAr : ((B - A : ℕ) : ℝ) ≤ D := by exact_mod_cast (by omega : B - A ≤ D)
  have hrestr : (rest : ℝ) ≤ D := by exact_mod_cast hrestlt.le
  have hsplitR : (L : ℝ) = ((B - A + (D * L' + rest) : ℕ) : ℝ) := by exact_mod_cast hsplit
  calc ‖∑ x ∈ Finset.range (B - A), f (A + x) +
        (∑ x ∈ Finset.range (D * L'), f (A + ((B - A) + x)) +
          ∑ x ∈ Finset.range rest, f (A + ((B - A) + (D * L' + x))))‖
      ≤ ‖∑ x ∈ Finset.range (B - A), f (A + x)‖ +
        (‖∑ x ∈ Finset.range (D * L'), f (A + ((B - A) + x))‖ +
          ‖∑ x ∈ Finset.range rest, f (A + ((B - A) + (D * L' + x)))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ D + (ε / 2 * L + D) := by
        refine add_le_add (hfirst.trans hBAr) (add_le_add hmidb ?_)
        have : ∑ x ∈ Finset.range rest, f (A + ((B - A) + (D * L' + x))) =
            ∑ x ∈ Finset.range rest, f (A + ((B - A) + D * L') + x) := by
          refine Finset.sum_congr rfl fun x _ => ?_; congr 1; ring
        rw [this]; exact hthird.trans hrestr
    _ ≤ ε * (L : ℝ) := by linarith

/-- Paper: proof of `b:automatic-normality` (the Weyl step, uniform in the start). If `c_j` is
irrational for some `1 ≤ j ≤ d` and `c_i` is rational for `j < i ≤ d`, then
`m ↦ e(∑_{i ≤ d} c_i m^i)` has small interval sums uniformly in the start. The proof follows
`PisotNumeration.caperH_negl_high` (provenance: `PisotNumeration/CAperHigh.lean`). -/
theorem normal_unifSmall_high (c : ℕ → ℝ) {d j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d)
    (hirr : Irrational (c j)) (hrat : ∀ i, j < i → i ≤ d → ∃ q : ℚ, c i = q) :
    NormalUnifSmall (fun m => e (∑ i ∈ Finset.range (d + 1), c i * (m : ℝ) ^ i)) := by
  choose! qf hqf using hrat
  obtain ⟨D, hD0, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ Finset.Ico (j + 1) (d + 1), (qf i).den ∣ D :=
    ⟨∏ i ∈ Finset.Ico (j + 1) (d + 1), (qf i).den, Finset.prod_pos fun i _ => (qf i).den_pos,
      fun i hi => Finset.dvd_prod_of_mem _ hi⟩
  refine normal_unifSmall_of_residues (f := fun m : ℕ =>
    e (∑ i ∈ Finset.range (d + 1), c i * (m : ℝ) ^ i)) hD0 (fun m => (norm_e _).le) fun s _ => ?_
  set a : ℝ := ∑ i ∈ Finset.Ico (j + 1) (d + 1), c i * (s : ℝ) ^ i with ha
  have hpoly := normal_unifSmall_poly (PisotNumeration.caperH_low c j D s) hj
    (PisotNumeration.caperH_low_natDegree c j D s)
    (by
      rw [PisotNumeration.caperH_low_coeff]
      have : ((D : ℝ) ^ j) = ((D ^ j : ℕ) : ℝ) := by push_cast; rfl
      rw [this]
      exact hirr.mul_natCast (pow_ne_zero _ hD0.ne'))
  refine normal_unifSmall_congr (normal_unifSmall_const_mul hpoly (e a) (norm_e a).le)
    fun k => ?_
  have hshift : ∀ i ∈ Finset.Ico (j + 1) (d + 1), ∃ z : ℤ,
      c i * ((D : ℝ) * k + s) ^ i = c i * (s : ℝ) ^ i + z := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    rw [hqf i (by omega) (by omega)]
    exact PisotNumeration.caperH_int_shift (hdvd i hi) i s k
  choose! z hz using hshift
  have hsplit : ∑ i ∈ Finset.range (d + 1), c i * (((D * k + s : ℕ) : ℝ)) ^ i =
      (PisotNumeration.caperH_low c j D s).eval (k : ℝ) +
        (a + ((∑ i ∈ Finset.Ico (j + 1) (d + 1), z i : ℤ) : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ d + 1 by omega),
      PisotNumeration.caperH_low_eval, ha]
    push_cast
    rw [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hz i hi
  show _ = e (∑ i ∈ Finset.range (d + 1), c i * (((D * k + s : ℕ) : ℝ)) ^ i)
  rw [hsplit, add_comm, e_add, e_add_int, mul_comm]

/-- The arc `[c/R, (c+1)/R)` contains `y/R` exactly when `⌊y⌋ ≡ c (mod R)`. -/
theorem normal_arc_contains_iff (R : ℕ) (hR : 0 < R) (c : ℕ) (y : ℝ) :
    (CircleArc.mk ((c : ℝ) / R) (1 / R) (by positivity)
        (by rw [div_le_one (by exact_mod_cast hR)]; exact_mod_cast hR)).contains (y / R) ↔
      ((Int.floor y : ℤ) : ZMod R) = (c : ZMod R) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  unfold CircleArc.contains
  simp only
  set z : ℤ := Int.floor y - c with hz
  set s : ℤ := z % R with hs
  set Q : ℤ := z / R with hQ
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by exact_mod_cast hR.ne')
  have hsR : s < R := Int.emod_lt_of_pos _ (by exact_mod_cast hR)
  have hzsQ : z = s + R * Q := by
    have := Int.emod_add_ediv_mul z R
    rw [hs, hQ]; linarith
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  have hy : y / R - c / R = ((s : ℝ) + Int.fract y) / R + (Q : ℝ) := by
    have hfy := Int.floor_add_fract y
    have hzr : (z : ℝ) = (s : ℝ) + R * Q := by exact_mod_cast hzsQ
    have hfl : (Int.floor y : ℝ) = z + c := by rw [hz]; push_cast; ring
    have h1 : y - c = (s : ℝ) + R * Q + Int.fract y := by linarith
    rw [← sub_div, h1]
    field_simp
    ring
  rw [hy, Int.fract_add_intCast]
  have hsr0 : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hsrR : (s : ℝ) + 1 ≤ R := by exact_mod_cast hsR
  rw [Int.fract_eq_self.mpr ⟨by positivity, by rw [div_lt_one hRr]; linarith⟩,
    div_lt_div_iff_of_pos_right hRr]
  have hcast : ((Int.floor y : ℤ) : ZMod R) = (c : ZMod R) ↔ s = 0 := by
    rw [← sub_eq_zero, show ((Int.floor y : ℤ) : ZMod R) - (c : ZMod R) = ((z : ℤ) : ZMod R) by
      rw [hz]; push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd, hs]
    exact Int.dvd_iff_emod_eq_zero
  rw [hcast]
  constructor
  · intro h
    by_contra hne
    have : (1 : ℤ) ≤ s := by omega
    have : (1 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  · intro h
    rw [h]; push_cast; linarith

theorem normal_rat_of_not_irrational {x : ℝ} (h : ¬ Irrational x) : ∃ q : ℚ, x = q := by
  unfold Irrational at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.symm⟩

/-- The highest irrational nonconstant coefficient. -/
theorem normal_highest_irrational (P : Polynomial ℝ) (hP : ¬ RationalNonconstantCoeffs P) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ P.natDegree ∧ Irrational (P.coeff j) ∧
      ∀ i, j < i → i ≤ P.natDegree → ∃ q : ℚ, P.coeff i = q := by
  have hex : ∃ i, 1 ≤ i ∧ Irrational (P.coeff i) := by
    by_contra h
    push Not at h
    apply hP
    intro i hi
    exact normal_rat_of_not_irrational (h i hi)
  set S := (Finset.Icc 1 P.natDegree).filter fun i => Irrational (P.coeff i) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi, hirr⟩ := hex
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, ?_⟩, hirr⟩⟩
    by_contra hlt
    push Not at hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hirr
    exact hirr ⟨0, by simp⟩
  set j := S.max' hne
  have hj := Finset.mem_filter.mp (S.max'_mem hne)
  refine ⟨j, (Finset.mem_Icc.mp hj.1).1, (Finset.mem_Icc.mp hj.1).2, hj.2, fun i hi hid => ?_⟩
  apply normal_rat_of_not_irrational
  intro hirr
  have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hid⟩, hirr⟩
  have := S.le_max' i this
  omega

/-- Paper: proof of `b:automatic-normality`: for an irrational nonconstant coefficient every
start has at least `l/(2R)` hits of every residue, for all large `l`. -/
theorem normal_irrational_hits (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (hP : ¬ RationalNonconstantCoeffs P) (R : ℕ) [NeZero R]
    (c : ℕ) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ n : ℕ,
      (l : ℝ) ≤ 2 * (R : ℝ) * ((normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n)
        (c : ZMod R)).card : ℝ) := by
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  obtain ⟨j, hj1, hjd, hirr, hrat⟩ := normal_highest_irrational P hP
  set H : ℕ := 64 * R ^ 2 with hH
  have hHpos : 0 < H := by positivity
  set E : ℝ := 1 / (4 * R * H) with hE
  have hEpos : 0 < E := by positivity
  -- each mode is uniformly small
  have hmodes : ∀ k : ℤ, ∃ L₁ : ℕ, k ≠ 0 → ∀ L : ℕ, L₁ ≤ L → ∀ A : ℕ,
      ‖∑ m ∈ Finset.range L, e ((k : ℝ) * (P.eval (((A + m : ℕ) : ℝ)) / R))‖ ≤ E * L := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0, fun h => absurd hk h⟩
    have hsmall := normal_unifSmall_high (fun i => (k : ℝ) * P.coeff i / R) hj1 hjd
      (by
        have h1 : Irrational ((k : ℝ) * P.coeff j) := hirr.intCast_mul hk
        have h2 : (k : ℝ) * P.coeff j / R = (k : ℝ) * P.coeff j * ((R : ℚ)⁻¹ : ℚ) := by
          push_cast; ring
        rw [h2]
        exact h1.mul_ratCast (inv_ne_zero (by exact_mod_cast hRpos.ne')))
      (fun i hi hid => by
        obtain ⟨q, hq⟩ := hrat i hi hid
        exact ⟨k * q / R, by rw [hq]; push_cast; ring⟩)
    obtain ⟨L₁, hL₁⟩ := hsmall E hEpos
    refine ⟨L₁, fun _ L hL A => ?_⟩
    have h := hL₁ L hL A
    convert h using 4 with m _
    rw [Polynomial.eval_eq_sum_range, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  choose L₁ hL₁ using hmodes
  set l₀ := ((Finset.Ioo (-(H : ℤ)) H).sup L₁) + 1 with hl₀
  refine ⟨l₀, fun l hl n => ?_⟩
  have hlpos : 0 < l := by omega
  have hlr : (0 : ℝ) < l := by exact_mod_cast hlpos
  set phase : Fin l → ℝ := fun p => P.eval (((n + p.val : ℕ) : ℝ)) / R with hphase
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ p : Fin l, e ((k : ℝ) * phase p)‖ ≤ (l : ℝ) * E := by
    intro k hk hkH
    have hkmem : k ∈ Finset.Ioo (-(H : ℤ)) H := by
      rw [Finset.mem_Ioo]; constructor <;> [linarith [neg_abs_le k]; linarith [le_abs_self k]]
    have hle : L₁ k ≤ l := le_trans (Finset.le_sup hkmem) (by omega)
    have h := hL₁ k hk l hle n
    rw [Fin.sum_univ_eq_sum_range (fun m => e ((k : ℝ) * (P.eval (((n + m : ℕ) : ℝ)) / R)))]
    linarith
  set I : ArcSet := (CircleArc.mk ((c : ℝ) / R) (1 / R) (by positivity)
    (by rw [div_le_one hRr]; exact_mod_cast hRpos)).asArcSet with hI
  have hdisc := PowerTransfer.original_finite_arc_discrepancy phase hlr hHpos hEpos.le hmode I
  have hIlen : I.length = 1 / R := rfl
  rw [hIlen, div_self hlr.ne', one_mul, one_mul] at hdisc
  have hsqrtH : Real.sqrt (H : ℝ) = 8 * R := by
    rw [hH]; push_cast
    rw [show (64 : ℝ) * (R : ℝ) ^ 2 = (8 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrtH] at hdisc
  have hHE : (H : ℝ) * E = 1 / (4 * R) := by
    rw [hE]; field_simp
  rw [hHE] at hdisc
  -- the arc count is the hit count
  have hcount : (Finset.univ.filter fun p : Fin l => (phase p : UnitAddCircle) ∈ I.carrier) =
      normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n) (c : ZMod R) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, normalHitSet]
    rw [hI]
    simp only [CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff]
    exact normal_arc_contains_iff R hRpos c _
  rw [hcount] at hdisc
  rw [abs_le] at hdisc
  have h1 := hdisc.1
  set κ := ((normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n)
    (c : ZMod R)).card : ℝ)
  have h2 : 1 / (2 * R) ≤ κ / l := by
    have : 2 / (8 * (R : ℝ)) + 1 / (4 * R) = 1 / (2 * R) := by field_simp; ring
    have h3 : 1 / (R : ℝ) - 1 / (2 * R) = 1 / (2 * R) := by field_simp; ring
    linarith
  rw [div_le_div_iff₀ (by positivity) hlr] at h2
  linarith

/-- Paper: proof of `b:automatic-normality`, positions for an irrational nonconstant
coefficient. -/
theorem normPositionsIrrational_holds : NormPositionsIrrationalStatement := by
  intro P hdeg hlc hP R _ c b u v hu huv _
  obtain ⟨l₀, hl₀⟩ := normal_irrational_hits P hdeg hlc hP R c
  obtain ⟨γ₀, hγ₀, hcount⟩ := normal_window_count hu huv b
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  refine ⟨γ₀, 2 * (R : ℝ), P.natDegree, l₀, hγ₀, by positivity, fun l hl => ?_⟩
  filter_upwards [hcount] with X hX
  refine hX.trans ?_
  have hsub : ((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => b = true → Nat.Prime n) ⊆
      (Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => (b = true → Nat.Prime n) ∧
        normalResidueWord (.polynomial P hdeg hlc) R l n ∈
          Transfer.polynomialResidueWordFinset R P.natDegree l ∧
        (l : ℝ) ≤ 2 * (R : ℝ) * ((normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n)
          (c : ZMod R)).card : ℝ) := by
    intro n hn
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, hnp, normal_poly_residueWord_mem P hdeg hlc R l n,
      hl₀ l hl n⟩
  exact_mod_cast Finset.card_le_card hsub

end GelfondSarnak.AutomaticOrbits
