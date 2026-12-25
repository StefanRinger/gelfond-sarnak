import GelfondSarnak.PisotNumeration.CSampTranslate

/-!
# The reserved-row law for the monomial rows, and weighted counting

Paper, proof of Proposition `c:arithmetic-sampling`, equation `c:reserved-row-law` for the
row weight `𝒲(y, u)` of the monomial rows (`csampRowWeight`) at a point `y` satisfying
`c:row-independence`, and its use in the slope and offset tests: "Equation
`c:reserved-row-law` gives means `O(N^{−20K_0})` and discrepancy … The forbidden arcs have
length …".

* `csmp2_rowWeight_law`: `‖𝔼_{u∈[U]} 𝒲(y,u) e(u ∑_R a_R R(y)) − 1_{a=0}‖ ≤ N^{−20K}` over the
  reserved rows `R`, for integral `a` through `N^B`;
* `csmp2_law_count`: for any finite law, the mass of `‖x_u‖ < ρ/2` from character means
  through `H` (a tent);
* `csmp2_weighted_small`: at such `y`, for a nonzero reserved array `a` whose multiples
  `h a`, `0 < |h| ≤ H`, stay within `N^B`,
  `𝔼_u 𝒲(y,u) 1[‖u ∑ a_R R(y)‖ < ρ/2] ≤ 4(ρ + 2N^{−20K} + 2/(ρH))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer

variable {g r s : ℕ} {lset : Finset ℕ}

/-- The value of a reserved array at `y`: `∑_R a_R R(y)` over the reserved rows. -/
def csmp2ResVal (α : Fin r → ℝ) (mm : Fin g → ℤ) (a : CSampResv g r s lset → ℤ) (y : ℝ) : ℝ :=
  ∑ R, (a R : ℝ) * csampRowValue α mm R.1 y

/-- Paper: c:reserved-row-law for the monomial row weight. -/
theorem csmp2_rowWeight_law (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g r s lset α mm N K y →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → ∀ a : CSampResv g r s lset → ℤ,
        (∀ R, |(a R : ℝ)| ≤ N ^ (B : ℝ)) →
        ‖cupMean U (fun u => (csampRowWeight g r s lset 1 N A α mm y u : ℂ) *
            e (csmp2ResVal α mm a y * u)) - (if a = 0 then 1 else 0)‖ ≤
          N ^ (-(20 * (K : ℝ))) := by
  obtain ⟨N₁, hres⟩ := csamp_reserved_row_law r A B K s hA hs hK
  refine ⟨N₁, fun N hN g hg lset α mm y hind U hU a ha => ?_⟩
  have hrow := csamp_rowIndep_sum _ hind
  have hord : ∀ R : CSampConstr g r s lset, csampConstrOrder R ≤ s :=
    fun R => csampRowOrder_le R.1
  have h := hres N hN (CSampConstr g r s lset) (CSampResv g r s lset)
    (csamp_card_constr_le hg) csampConstrOrder hord (csampConstrValue α mm y)
    (fun R => csampRowValue α mm R.1 y) hrow U hU 1 le_rfl (by norm_num) a ha 1
  rw [csamp_intervalMean_one] at h
  exact h

/-- Counting small values under a finite law through one tent. -/
theorem csmp2_law_count {κ : Type*} [Fintype κ] (p : FiniteLaw κ) (x : κ → ℝ) {ρt C : ℝ}
    (hρ : 0 < ρt) (hρ2 : ρt ≤ 1 / 2) (Hn : ℕ) (hH : 1 ≤ Hn) (hC : 0 ≤ C)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn → ‖p.complex (fun u => e ((k : ℝ) * x u))‖ ≤ C) :
    p.real (fun u => if circleNorm (x u) < ρt / 2 then 1 else 0) ≤
      2 * (ρt + C + 2 / (ρt * Hn)) := by
  let coord : κ → Unit → UnitAddCircle := fun u _ => ((x u : ℝ) : UnitAddCircle)
  have hmode' : ∀ k ∈ frequencyBox Unit Hn, k ≠ 0 →
      ‖p.complex (fun u => productCirclePhase k (coord u))‖ ≤ C := by
    intro k hk hk0
    have hk0' : k () ≠ 0 := fun h => hk0 (funext fun i => by cases i; exact h)
    have hkb : |k ()| ≤ (Hn : ℤ) := (mem_frequencyBox Hn k).mp hk ()
    have hphase : ∀ u, productCirclePhase k (coord u) = e ((k () : ℝ) * x u) := by
      intro u
      have := productCirclePhase_real k (fun _ => x u)
      simpa [Fintype.sum_unique] using this
    simp_rw [hphase]
    exact hmode (k ()) hk0' hkb
  have hmean := productTent_mean_one p (fun _ : Unit => ρt) (fun _ => hρ) (fun _ => hρ2) Hn hH
    coord hC hmode'
  simp only [inverseRadiusProduct, Finset.univ_unique, Finset.prod_singleton,
    Finset.sum_singleton] at hmean
  have hreal : p.real (fun u => productTentWeight (fun _ : Unit => ρt) (coord u)) =
      p.real (fun u => Fourier.circleTent ρt (x u) / ρt) := by
    unfold FiniteLaw.real
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [productTentWeight, normalizedTent, coord]
  rw [hreal] at hmean
  have hsum : p.real (fun u => Fourier.circleTent ρt (x u)) ≤ ρt + C + 2 / (ρt * Hn) := by
    have h1 := (abs_le.mp hmean).2
    have h2 : p.real (fun u => Fourier.circleTent ρt (x u) / ρt) =
        p.real (fun u => Fourier.circleTent ρt (x u)) / ρt := by
      unfold FiniteLaw.real; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [h2] at h1
    have h3 : p.real (fun u => Fourier.circleTent ρt (x u)) / ρt ≤
        1 + (ρt⁻¹ * C + ρt⁻¹ * (2 / (ρt * Hn))) := by linarith
    rw [div_le_iff₀ hρ] at h3
    calc p.real (fun u => Fourier.circleTent ρt (x u))
        ≤ (1 + (ρt⁻¹ * C + ρt⁻¹ * (2 / (ρt * Hn)))) * ρt := h3
      _ = ρt + C + 2 / (ρt * Hn) := by field_simp; ring
  have hpt : ∀ u, (if circleNorm (x u) < ρt / 2 then (1 : ℝ) else 0) ≤
      2 * Fourier.circleTent ρt (x u) := by
    intro u
    split_ifs with hsmall
    · unfold Fourier.circleTent
      have : ‖((x u : ℝ) : UnitAddCircle)‖ / ρt ≤ 1 / 2 := by
        rw [div_le_iff₀ hρ]
        have : ‖((x u : ℝ) : UnitAddCircle)‖ = circleNorm (x u) := rfl
        linarith
      have h1 : (1 : ℝ) / 2 ≤ max 0 (1 - ‖((x u : ℝ) : UnitAddCircle)‖ / ρt) :=
        le_trans (by linarith) (le_max_right _ _)
      linarith
    · have := Fourier.circleTent_nonneg ρt (x u)
      linarith
  have hmono : p.real (fun u => if circleNorm (x u) < ρt / 2 then (1 : ℝ) else 0) ≤
      p.real (fun u => 2 * Fourier.circleTent ρt (x u)) := by
    unfold FiniteLaw.real
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u) (p.nonneg u)
  have hlin : p.real (fun u => 2 * Fourier.circleTent ρt (x u)) =
      2 * p.real (fun u => Fourier.circleTent ρt (x u)) := by
    unfold FiniteLaw.real; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; ring
  rw [hlin] at hmono
  linarith

/-- The finite law on `[U] = {1, …, U}` with weights proportional to `w ≥ 0`. -/
def csmp2WLaw (U : ℕ) (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (hS : 0 < cupRealMean U w) :
    FiniteLaw ↥(Finset.Icc 1 U) where
  weight n := w (n : ℕ) / (U * cupRealMean U w)
  nonneg n := by
    have hU : (0 : ℝ) < U := by
      by_contra h
      have : (U : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
      rw [cupRealMean, this, inv_zero, zero_mul] at hS
      exact lt_irrefl _ hS
    exact div_nonneg (hw _) (by positivity)
  total := by
    have hU : (0 : ℝ) < U := by
      by_contra h
      have : (U : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
      rw [cupRealMean, this, inv_zero, zero_mul] at hS
      exact lt_irrefl _ hS
    rw [← Finset.sum_div, Finset.sum_coe_sort (Finset.Icc 1 U) (fun n : ℕ => w (n : ℤ))]
    rw [div_eq_one_iff_eq (by positivity), cupRealMean]
    field_simp

theorem csmp2WLaw_real (U : ℕ) (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (hS : 0 < cupRealMean U w)
    (f : ℤ → ℝ) :
    (csmp2WLaw U w hw hS).real (fun n => f (n : ℕ)) =
      cupRealMean U (fun n => w n * f n) / cupRealMean U w := by
  unfold FiniteLaw.real csmp2WLaw
  simp only
  set S := cupRealMean U w with hSdef
  rw [Finset.sum_coe_sort (Finset.Icc 1 U) (fun n : ℕ => w (n : ℤ) / (U * S) * f (n : ℤ))]
  rw [show cupRealMean U (fun n => w n * f n) =
    (U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, w (n : ℤ) * f (n : ℤ) from rfl]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem csmp2WLaw_complex (U : ℕ) (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (hS : 0 < cupRealMean U w)
    (f : ℤ → ℂ) :
    (csmp2WLaw U w hw hS).complex (fun n => f (n : ℕ)) =
      cupMean U (fun n => (w n : ℂ) * f n) / (cupRealMean U w : ℂ) := by
  unfold FiniteLaw.complex csmp2WLaw
  simp only
  set S := cupRealMean U w with hSdef
  rw [Finset.sum_coe_sort (Finset.Icc 1 U) (fun n : ℕ =>
    ((w (n : ℤ) / (U * S) : ℝ) : ℂ) * f (n : ℤ))]
  rw [show cupMean U (fun n => (w n : ℂ) * f n) =
    (U : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 U, (w (n : ℤ) : ℂ) * f (n : ℤ) from rfl]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring

/-- Paper: c:arithmetic-sampling (the slope tests and the offsets): at a point `y`
satisfying `c:row-independence`, the weighted mass of the small values of `u θ`,
`θ = ∑_R a_R R(y)` for a nonzero reserved array `a` whose multiples through `H` stay within
`N^B`. -/
theorem csmp2_weighted_small (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g r s lset α mm N K y →
      ∀ U : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → ∀ a : CSampResv g r s lset → ℤ, a ≠ 0 →
      ∀ Hn : ℕ, 1 ≤ Hn → (∀ (h : ℤ), |h| ≤ Hn → ∀ R, |((h * a R : ℤ) : ℝ)| ≤ N ^ (B : ℝ)) →
      ∀ ρt : ℝ, 0 < ρt → ρt ≤ 1 / 2 →
        cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm y u *
          (if circleNorm (u * csmp2ResVal α mm a y) < ρt / 2 then 1 else 0)) ≤
          4 * (ρt + 2 * N ^ (-(20 * (K : ℝ))) + 2 / (ρt * Hn)) := by
  obtain ⟨N₁, hlaw⟩ := csmp2_rowWeight_law r A B K s hA hs hK
  have ev := (Filter.eventually_ge_atTop N₁).and <| (Filter.eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le 2 (p := -(20 * (K : ℝ))) (q := 0) (by
      have : (1 : ℝ) ≤ K := by
        have := csamp_res_K_facts hs hK; exact_mod_cast this.2.2.2.2
      linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N₀, fun N hN g hg lset α mm y hind U hU a ha0 Hn hH hha ρt hρ hρ2 => ?_⟩
  obtain ⟨hN1', hN1, e1⟩ := hN₀ N hN
  rw [Real.rpow_zero] at e1
  set η : ℝ := N ^ (-(20 * (K : ℝ))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by linarith
  set w : ℤ → ℝ := fun u => csampRowWeight g r s lset 1 N A α mm y u with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n =>
    csampWeight_nonneg (by norm_num) (by linarith) _ _ _ _
  -- the mean weight
  have hS := hlaw N hN1' g hg lset α mm y hind U hU 0
    (fun R => by simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity)
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, csmp2ResVal,
    e_zero, mul_one, if_true] at hS
  rw [csamp_cupMean_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hS
  have hSlo : 1 / 2 ≤ cupRealMean U w := by have := (abs_le.mp hS).1; linarith
  have hShi : cupRealMean U w ≤ 2 := by have := (abs_le.mp hS).2; linarith
  have hSpos : 0 < cupRealMean U w := by linarith
  set p := csmp2WLaw U w hw0 hSpos
  set θ : ℝ := csmp2ResVal α mm a y with hθ
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖p.complex (fun n => e ((k : ℝ) * (((n : ℕ) : ℤ) * θ)))‖ ≤ 2 * η := by
    intro k hk hkH
    have hka : (fun R => k * a R) ≠ 0 := by
      intro h0
      apply ha0
      funext R
      have := congrFun h0 R
      simpa [hk] using this
    have h := hlaw N hN1' g hg lset α mm y hind U hU (fun R => k * a R)
      (fun R => hha k hkH R)
    rw [if_neg hka, sub_zero] at h
    have hval : csmp2ResVal α mm (fun R => k * a R) y = k * θ := by
      rw [hθ]; unfold csmp2ResVal; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_; push_cast; ring
    rw [hval] at h
    have hc := csmp2WLaw_complex U w hw0 hSpos (fun n => e ((k : ℝ) * ((n : ℝ) * θ)))
    have hc' : p.complex (fun n => e ((k : ℝ) * (((n : ℕ) : ℤ) * θ))) =
        cupMean U (fun n => (w n : ℂ) * e ((k : ℝ) * ((n : ℝ) * θ))) /
          (cupRealMean U w : ℂ) := by
      rw [← hc]
    rw [hc', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos,
      div_le_iff₀ hSpos]
    have heq : (fun n : ℤ => (w n : ℂ) * e ((k : ℝ) * ((n : ℝ) * θ))) =
        fun n : ℤ => (w n : ℂ) * e ((k * θ) * n) := by
      funext n; congr 2; ring
    rw [heq]
    calc _ ≤ η := h
      _ ≤ 2 * η * (1 / 2) := by linarith
      _ ≤ 2 * η * cupRealMean U w := by gcongr
  have hcnt := csmp2_law_count p (fun n => (((n : ℕ) : ℤ) : ℝ) * θ) hρ hρ2 Hn hH (by positivity)
    hmode
  have hr := csmp2WLaw_real U w hw0 hSpos
    (fun n => if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0)
  have hr' : p.real (fun n => if circleNorm ((((n : ℕ) : ℤ) : ℝ) * θ) < ρt / 2 then 1 else 0) =
      cupRealMean U (fun n => w n * if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0) /
        cupRealMean U w := by
    rw [← hr]
  rw [hr', div_le_iff₀ hSpos] at hcnt
  have hb : 0 ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) := by positivity
  calc cupRealMean U (fun n => w n * if circleNorm ((n : ℝ) * θ) < ρt / 2 then 1 else 0)
      ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) * cupRealMean U w := hcnt
    _ ≤ 2 * (ρt + 2 * η + 2 / (ρt * Hn)) * 2 := by gcongr
    _ = 4 * (ρt + 2 * η + 2 / (ρt * Hn)) := by ring

end GelfondSarnak.PisotNumeration
