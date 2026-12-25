import GelfondSarnak.Morphic.ReturnPrefixError
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Non-vanishing of `g(z)|_𝓡` and the return asymptotics on prefix rows

Paper, subsection d:returns: "The functional `g(z)|_𝓡` never vanishes, by independence of
distinct eigenspaces."

* `ReturnJordan` (proved in `ReturnJordanProof.lean`): the Jordan analysis of the
  return-length recurrence: `ρ`, `h`, the retained roots `ρζ_i` (`ζ_i` distinct, at least one)
  with columns `v_i` that are nonzero eigenfunctionals on `𝓡` ((d:return-eigen)), and
  (d:return-asymptotic) on the return rows in complex form
  `(VL_m − Λ^mVr)/(m^hρ^m) − Σ_i ζ_i^m Vv_i → 0`;
* `orbitZ_approx`, `norm_eq_one_of_mem_orbitZ`: every point of `Z` is approached by `S^m1` with
  `m → +∞`, and has coordinates of modulus one;
* `psi_real`: `Σ_i z_i Vv_i` is real on `Z` for return rows (from the asymptotic);
* `phiV_iterate`, `psi_span`: `g(z)|_𝓡 ≠ 0` on `Z` (Vandermonde for the distinct `ρζ_i`, iterating
  (d:return-eigen));
* `returnRow_of_positions`: the difference of the prefix rows at two occurrences of the
  same active letter is a return row;
* `returnAsymptoticsCore_of`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

theorem norm_eq_one_of_mem_orbitZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) (i : Fin n) : ‖z i‖ = 1 := by
  have hcl : IsClosed {w : Fin n → ℂ | ‖w i‖ = 1} :=
    isClosed_eq ((continuous_apply i).norm) continuous_const
  have hsub : orbitZ ζ ⊆ {w : Fin n → ℂ | ‖w i‖ = 1} := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨m, rfl⟩
    simp [norm_zpow, hζ i]
  exact hsub hz

/-- Every point of `Z` is approached by `S^m1` with `m → +∞`. -/
theorem orbitZ_approx {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ ‖(fun i => ζ i ^ m) - z‖ < ε := by
  obtain ⟨_, ⟨m₀, rfl⟩, hm₀⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  obtain ⟨L, hL, hLζ⟩ := exists_large_return hζ (ε := ε / 2) (by positivity) (N + m₀.natAbs)
  refine ⟨(m₀ + L).toNat, by omega, ?_⟩
  have hpow : (fun i => ζ i ^ (m₀ + L).toNat) = fun i => ζ i ^ m₀ * ζ i ^ L := by
    funext i
    have hne : ζ i ≠ 0 := ne_zero_of_norm_one (hζ i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hne, zpow_natCast]
  rw [hpow]
  have h1 : ‖(fun i => ζ i ^ m₀ * ζ i ^ L) - fun i => ζ i ^ m₀‖ ≤ ε / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [Pi.sub_apply]
    rw [show ζ i ^ m₀ * ζ i ^ L - ζ i ^ m₀ = ζ i ^ m₀ * (ζ i ^ L - 1) by ring, norm_mul,
      norm_zpow, hζ i, one_zpow, one_mul]
    exact (hLζ i).le
  have h2 : ‖(fun i => ζ i ^ m₀) - z‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hm₀
  calc _ = ‖((fun i => ζ i ^ m₀ * ζ i ^ L) - fun i => ζ i ^ m₀) + ((fun i => ζ i ^ m₀) - z)‖ := by
        congr 1
        abel
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- `φ_i(V) = Vv_i`. -/
def phiV {n : ℕ} (v : Fin n → D.Letter → ℂ) (V : D.Letter → ℚ) (i : Fin n) : ℂ :=
  ∑ c, (V c : ℂ) * v i c

theorem phiV_vecMul {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (i : Fin n) :
    D.phiV v (Matrix.vecMul U D.incidenceQ) i = ρ * ζ i * D.phiV v U i := by
  unfold phiV
  simp only [cast_vecMul_incidenceQ]
  exact D.eigen_returnSpace_rho heig hU i

/-- Iterating (d:return-eigen) on `𝓡`. -/
theorem phiV_iterate {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ}
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    (m : ℕ) : ∀ {U : D.Letter → ℚ}, U ∈ D.returnSpace a₀ →
      (fun W => Matrix.vecMul W D.incidenceQ)^[m] U ∈ D.returnSpace a₀ ∧
      ∀ i, D.phiV v ((fun W => Matrix.vecMul W D.incidenceQ)^[m] U) i =
        ((ρ : ℂ) * ζ i) ^ m * D.phiV v U i := by
  induction m with
  | zero => intro U hU; exact ⟨hU, fun i => by simp⟩
  | succ m ih =>
    intro U hU
    obtain ⟨hmem, hval⟩ := ih hU
    rw [Function.iterate_succ_apply']
    refine ⟨D.vecMul_mem_returnSpace hmem, fun i => ?_⟩
    rw [D.phiV_vecMul heig hmem i, hval i]
    ring

/-- A functional `V ↦ Σ_i w_i Vv_i` vanishing on the return rows vanishes on `𝓡`. -/
theorem psi_span {a₀ : D.Letter} {n : ℕ} {v : Fin n → D.Letter → ℂ} {w : Fin n → ℂ}
    (h : ∀ V ∈ D.returnRows a₀, ∑ i, w i * D.phiV v V i = 0) {U : D.Letter → ℚ}
    (hU : U ∈ D.returnSpace a₀) : ∑ i, w i * D.phiV v U i = 0 := by
  induction hU using Submodule.span_induction with
  | mem V hV => exact h V hV
  | zero => simp [phiV]
  | add x y _ _ hx hy =>
    have e : ∀ i, D.phiV v (x + y) i = D.phiV v x i + D.phiV v y i := fun i => by
      simp [phiV, add_mul, Finset.sum_add_distrib]
    simp only [e, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    have e : ∀ i, D.phiV v (a • x) i = (a : ℂ) * D.phiV v x i := fun i => by
      simp [phiV, Finset.mul_sum, mul_assoc]
    simp only [e]
    have : ∑ i, w i * ((a : ℂ) * D.phiV v x i) = (a : ℂ) * ∑ i, w i * D.phiV v x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hx, mul_zero]

/-- The difference of the prefix rows at two occurrences of the same active letter is a return
row. -/
theorem returnRow_of_positions {a₀ a β : D.Letter} (ha : D.Active a₀ a) (hβ : D.Active a₀ β)
    {k i i' : ℕ} (hii : i < i') (hi : (D.letterIter k a)[i]? = some β)
    (hi' : (D.letterIter k a)[i']? = some β) :
    (fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) ∈ D.returnRows a₀ := by
  obtain ⟨s, hinf, hcount⟩ := exists_segment hii hi hi'
  refine ⟨β, s, hβ, ⟨k, a, ha, hinf⟩, ?_⟩
  funext c
  simp only [prefixRow, wordRow]
  rw [hcount c]
  push_cast
  ring

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`returnJordan_holds` in `ReturnJordanProof.lean`). Paper, subsection
d:returns, the Jordan analysis of the return-length
recurrence in the paragraph "On `𝓡*` consider `U` …": "Suppose the largest modulus `ρ` of these
other roots is at least one, and take their largest occurring Jordan degree `h`. For the retained
roots `α_i = ρζ_i`, let `φ_i = α_i^{-h}(U − α_iI)^hu_i/h!` […]. Extend these functionals by one
fixed real linear extension to columns `v_i` on all letters. […] On `𝓡`,
(d:return-asymptotic) `VL_m = Λ^mVr + m^hρ^m{Vg(S^m1) + o(1)}`, (d:return-eigen)." Here: there are
`1 ≤ ρ < Λ`, `h`, at least one retained root `ρζ_i` (`|ζ_i| = 1`, distinct), columns `v_i` that are
nonzero eigenfunctionals of `U` on the return rows, and the asymptotic in complex form
`(VL_m − Λ^mVr)/(m^hρ^m) − Σ_i ζ_i^m Vv_i → 0` on the return rows. -/
def ReturnJordan : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ (ρ : ℝ) (h n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      1 ≤ ρ ∧ ρ < Λ ∧ 0 < n ∧ (∀ i, ‖ζ i‖ = 1) ∧ Function.Injective ζ ∧
      (∀ V ∈ D.returnRows a₀, ∀ i,
        ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
          ρ * ζ i * ∑ c, (V c : ℂ) * v i c) ∧
      (∀ i, ∃ V ∈ D.returnRows a₀, ∑ c, (V c : ℂ) * v i c ≠ 0) ∧
      ∀ V ∈ D.returnRows a₀,
        Tendsto (fun m : ℕ =>
          (((∑ c, (V c : ℝ) * ((D.tile m c).length : ℝ) - Λ ^ m * ∑ c, (V c : ℝ) * r c) /
            ((m : ℝ) ^ h * ρ ^ m) : ℝ) : ℂ) -
          ∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c) atTop (𝓝 0)

theorem re_tendsto_zero {f : ℕ → ℂ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => (f m).re) atTop (𝓝 0) := by
  have := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at this
  exact this

theorem im_tendsto_zero {f : ℕ → ℂ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => (f m).im) atTop (𝓝 0) := by
  have := (Complex.continuous_im.tendsto 0).comp h
  rw [Complex.zero_im] at this
  exact this

/-- `ReturnAsymptoticsCore` from the Jordan analysis: the non-vanishing of `g(z)|_𝓡` "by
independence of distinct eigenspaces", and the asymptotic on prefix rows at two occurrences of
the same active letter. -/
theorem returnAsymptoticsCore_of (hJ : ReturnJordan) : ReturnAsymptoticsCore := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ hroot r hr0 hr
  obtain ⟨ρ, hh, n, ζ, v, hρ1, hρΛ, hn, hζ, hinj, heig, hne, hasym⟩ :=
    hJ D hD ν hν a₀ hgr hmass hpred Λ hΛ hroot r hr0 hr
  refine ⟨ρ, hh, n, ζ, v, hρ1, hρΛ, hζ, hinj, heig, ?_, ?_⟩
  · -- non-vanishing
    intro z hz
    by_contra hcon
    push Not at hcon
    -- `Σ_i z_i Vv_i` is real on the return rows
    have hreal : ∀ V ∈ D.returnRows a₀, (∑ i, z i * D.phiV v V i).im = 0 := by
      intro V hV
      by_contra him
      set δ := |(∑ i, z i * D.phiV v V i).im| with hδ
      have hδ0 : 0 < δ := abs_pos.mpr him
      set B := ∑ i, ‖D.phiV v V i‖ + 1 with hB
      have hB0 : 0 < B := by
        have : 0 ≤ ∑ i, ‖D.phiV v V i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      obtain ⟨N, hN⟩ :=
        Metric.tendsto_atTop.mp (im_tendsto_zero (hasym V hV)) (δ / 2) (by positivity)
      obtain ⟨m, hmN, hmz⟩ := orbitZ_approx hζ hz (ε := δ / (2 * B)) (by positivity) N
      have h1 := hN m hmN
      rw [Real.dist_eq, sub_zero, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
      have h2 : |(∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c).im - (∑ i, z i * D.phiV v V i).im| ≤
          δ / (2 * B) * B := by
        rw [← Complex.sub_im, ← Finset.sum_sub_distrib]
        refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        calc ∑ i, ‖ζ i ^ m * (∑ c, (V c : ℂ) * v i c) - z i * D.phiV v V i‖
            ≤ ∑ i, δ / (2 * B) * ‖D.phiV v V i‖ := Finset.sum_le_sum fun i _ => by
              rw [show ζ i ^ m * (∑ c, (V c : ℂ) * v i c) - z i * D.phiV v V i =
                (ζ i ^ m - z i) * D.phiV v V i by simp [phiV, sub_mul], norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have := norm_le_pi_norm ((fun i => ζ i ^ m) - z) i
              simp only [Pi.sub_apply] at this
              linarith
          _ = δ / (2 * B) * ∑ i, ‖D.phiV v V i‖ := by rw [Finset.mul_sum]
          _ ≤ δ / (2 * B) * B := by
              refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : δ / (2 * B) * B = δ / 2 := by field_simp
      rw [h3] at h2
      have h4 : δ ≤ |(∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c).im| +
          |(∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c).im - (∑ i, z i * D.phiV v V i).im| := by
        rw [hδ]
        have := abs_sub_abs_le_abs_sub (∑ i, z i * D.phiV v V i).im
          (∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c).im
        rw [abs_sub_comm] at this
        linarith [abs_sub_comm (∑ i, ζ i ^ m * ∑ c, (V c : ℂ) * v i c).im
          (∑ i, z i * D.phiV v V i).im]
      linarith
    -- hence `Σ_i z_i Vv_i = 0` on the return rows
    have hzero : ∀ V ∈ D.returnRows a₀, ∑ i, z i * D.phiV v V i = 0 := by
      intro V hV
      have hre : (∑ i, z i * D.phiV v V i).re = 0 := by
        have := hcon V hV
        rw [sum_mul_gCol] at this
        convert this using 2
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [phiV]
      exact Complex.ext hre (hreal V hV)
    -- Vandermonde for the distinct `ρζ_i`
    have hρ0 : (0 : ℝ) < ρ := by linarith
    have hαinj : Function.Injective fun i => (ρ : ℂ) * ζ i := by
      intro i j hij
      have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      exact hinj (mul_left_cancel₀ hρne hij)
    obtain ⟨V, hV, hVne⟩ := hne ⟨0, hn⟩
    have hVs : V ∈ D.returnSpace a₀ := Submodule.subset_span hV
    have hw : (fun i => z i * D.phiV v V i) = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hαinj fun j => ?_
      obtain ⟨hmem, hval⟩ := D.phiV_iterate heig (j : ℕ) hVs
      have := D.psi_span hzero hmem
      simp only [hval] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hz0 : z ⟨0, hn⟩ ≠ 0 := by
      intro h0
      have := norm_eq_one_of_mem_orbitZ hζ hz ⟨0, hn⟩
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := congrFun hw ⟨0, hn⟩
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact hz0 h0
    · exact hVne h0
  · -- the asymptotic on prefix rows
    intro k a i i' β ha hβ hi hi'
    have hconv : ∀ (W : D.Letter → ℚ) (s : ℝ), W ∈ D.returnRows a₀ →
        (∀ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) = s * (W c : ℝ)) →
        Tendsto (fun m : ℕ =>
          (∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) * ((D.tile m c).length : ℝ) -
            Λ ^ m * ∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) * r c) /
            ((m : ℝ) ^ hh * ρ ^ m) -
          ∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) *
            gCol v (fun j => ζ j ^ m) c) atTop (𝓝 0) := by
      intro W s hW hVW
      have hlim := (re_tendsto_zero (hasym W hW)).const_mul s
      rw [mul_zero] at hlim
      refine hlim.congr fun m => ?_
      simp only [hVW]
      rw [sum_mul_gCol]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      have e1 : ∀ c, (s * (W c : ℝ)) * ((D.tile m c).length : ℝ) =
          s * ((W c : ℝ) * ((D.tile m c).length : ℝ)) := fun c => by ring
      have e2 : ∀ c, (s * (W c : ℝ)) * r c = s * ((W c : ℝ) * r c) := fun c => by ring
      simp only [e1, e2, ← Finset.mul_sum]
      have e3 : ∀ j, (ζ j ^ m * ∑ c, ((s * (W c : ℝ) : ℝ) : ℂ) * v j c).re =
          s * (ζ j ^ m * ∑ c, (W c : ℂ) * v j c).re := fun j => by
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast
        ring
      simp only [e3, ← Finset.mul_sum]
      ring
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have hW := D.returnRow_of_positions ha hβ hlt hi hi'
      refine hconv _ (-1) hW fun c => ?_
      push_cast
      ring
    · subst heq
      refine tendsto_const_nhds.congr fun m => ?_
      simp
    · have hW := D.returnRow_of_positions ha hβ hgt hi' hi
      refine hconv _ 1 hW fun c => ?_
      push_cast
      ring

end

end GelfondSarnak.Morphic
