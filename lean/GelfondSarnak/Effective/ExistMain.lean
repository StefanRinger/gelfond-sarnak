import GelfondSarnak.Effective.ExistTerms

/-!
# Effective savings: the certificate search terminates

Paper: e:effective. From the gap data of `EffGapData` we construct a certificate that passes the
exact rational check. The function `θ^{-h/2} ‖B_h‖_F` is majorized by a trigonometric polynomial
with rational polar coordinates; the gap bounds its nonaveraging part strictly below one; then the
lower bound `s` of `θ^{h/2}`, the lacunary parameters `n`, `g`, the grid size `N` and finally the
precision `P` are chosen one after the other.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology
open scoped BigOperators

variable {d : ℕ}

/-- Paper: e:effective. A trigonometric majorant with rational polar coordinates, uniformly
between `f + ζ` and `f + 3 ζ`. -/
theorem effEx_majorant (f : C((Fin d → FrequencyCircle), ℝ)) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ (S : Finset (Fin d → ℤ)) (r φ : (Fin d → ℤ) → ℚ), (∀ k, 0 ≤ r k) ∧
      ∀ z, f z + ζ ≤ ∑ k ∈ S, (effExCoeff (r k) (φ k) * torusPhase k z).re ∧
        ∑ k ∈ S, (effExCoeff (r k) (φ k) * torusPhase k z).re ≤ f z + 3 * ζ := by
  obtain ⟨S, c, hS⟩ := bin_trig_approx (f + ContinuousMap.const _ (2 * ζ)) (ζ / 2) (by positivity)
  set η : ℝ := ζ / (2 * (S.card + 1))
  have hη : 0 < η := by positivity
  choose r φ hr hrφ using fun k => effEx_polar (c k) η hη
  refine ⟨S, r, φ, hr, fun z => ?_⟩
  have hdiff : |∑ k ∈ S, (c k * torusPhase k z).re -
      ∑ k ∈ S, (effExCoeff (r k) (φ k) * torusPhase k z).re| ≤ ζ / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ S, ((c k * torusPhase k z).re - (effExCoeff (r k) (φ k) * torusPhase k z).re)|
        ≤ ∑ k ∈ S, |(c k * torusPhase k z).re - (effExCoeff (r k) (φ k) * torusPhase k z).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S, η := Finset.sum_le_sum fun k _ => by
          rw [← Complex.sub_re, ← sub_mul]
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, torusPhase_norm, mul_one]
          exact hrφ k
      _ = S.card * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card + 1) * η := by gcongr; linarith
      _ = ζ / 2 := by simp only [η]; field_simp
  have h1 := abs_le.1 (hS z)
  have h2 := abs_le.1 hdiff
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at h1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Finitely many frequencies pass the kind test for common parameters `n` and `g`. -/
theorem effEx_kinds (σ : Substitution (Fin d)) (base : EffBase d)
    (kind : (Fin d → ℤ) → EffKind)
    (hkind : ∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k (kind k) = true)
    (S : Finset (Fin d → ℤ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ n g : ℕ, 1 ≤ n ∧ 1 ≤ g ∧ ∀ k ∈ S, effKindOK σ base n (h * g) k (kind k) = true := by
  choose n₀ hn₀ using hkind
  set n := S.sup n₀ + 1
  have hn : ∀ k ∈ S, n₀ k ≤ n := fun k hk => (Finset.le_sup hk).trans (Nat.le_succ _)
  have hG : ∀ k, ∃ G₀ : ℕ, k ∈ S → ∀ G ≥ G₀, effKindOK σ base n G k (kind k) = true := fun k => by
    by_cases hk : k ∈ S
    · obtain ⟨G₀, hG₀⟩ := hn₀ k n (hn k hk)
      exact ⟨G₀, fun _ => hG₀⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose G₀ hG₀ using hG
  refine ⟨n, S.sup G₀ + 1, Nat.le_add_left 1 _, Nat.le_add_left 1 _, fun k hk => ?_⟩
  refine hG₀ k hk _ ?_
  calc G₀ k ≤ S.sup G₀ + 1 := (Finset.le_sup hk).trans (Nat.le_succ _)
    _ ≤ h * (S.sup G₀ + 1) := Nat.le_mul_of_pos_left _ hh

/-- Paper: e:effective. The norm of `B_h` is bounded on the compact letter torus. -/
theorem effEx_bounded (σ : Substitution (Fin d)) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range (certContinuous σ h)).bddAbove
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun z => (hC ⟨z, rfl⟩).trans (le_max_left _ _)⟩

set_option linter.unusedVariables false in
/-- Paper: e:effective. Termination of the certificate search from the gap data: some
certificate with the given primitivity exponent passes the exact rational check. Primitivity
enters only through the hypothesis `effAux σ B`, so `hprim` is not used. -/
theorem effCert_exists_of_gap (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (base : EffBase d) (B : ℕ) (hB : effAux σ B = true)
    (hgap : EffGapData σ θ base) :
    ∃ c : EffCert d, c.B = B ∧ effCheck σ base c = true := by
  have hd : 0 < d := (of_decide_eq_true hB).1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h, ρ, kind, hh, hρ, hkind, hmean⟩ := hgap
  -- the margin
  obtain ⟨ζ, hζ, hρζ⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ρ + 5 * ζ ≤ 1 :=
    ⟨(1 - ρ) / 5, by linarith, by linarith⟩
  set a : ℝ := θ ^ (-((h : ℝ) / 2))
  -- the majorant
  obtain ⟨S, r, φ, hr, hG⟩ := effEx_majorant
    (⟨fun z => a * frobeniusNorm (additiveFourierProduct σ h z),
      continuous_const.mul (certContinuous σ h)⟩ : C((Fin d → FrequencyCircle), ℝ)) ζ hζ
  simp only [ContinuousMap.coe_mk] at hG
  have hfree := hmean S (fun k => effExCoeff (r k) (φ k)) (3 * ζ) fun z => (hG z).2
  -- the lower bound of `θ^{h/2}`
  obtain ⟨C, hC, hbd⟩ := effEx_bounded σ h
  obtain ⟨s, j, hs, hj, hsa, hpow⟩ := effEx_root σ θ hθ h (ζ / (4 * C)) (by positivity)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hquot : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) / (s : ℝ) ≤
      a * frobeniusNorm (additiveFourierProduct σ h z) + ζ / 4 := fun z => by
    have h0 : 0 ≤ frobeniusNorm (additiveFourierProduct σ h z) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hsa h0
    have h2 : frobeniusNorm (additiveFourierProduct σ h z) * (ζ / (4 * C)) ≤
        C * (ζ / (4 * C)) := mul_le_mul_of_nonneg_right (hbd z) (by positivity)
    have h3 : C * (ζ / (4 * C)) = ζ / 4 := by field_simp
    rw [mul_one_div] at h1
    linarith
  -- the lacunary parameters
  obtain ⟨n, g, hn, hg, hOK⟩ := effEx_kinds σ base kind hkind S h hh
  -- the terms
  set T : List (EffTerm d) := S.toList.map fun k => ⟨k, r k, φ k, kind k⟩ with hT
  have hTsum : ∀ F : EffTerm d → ℝ,
      (T.map F).sum = ∑ k ∈ S, F ⟨k, r k, φ k, kind k⟩ := fun F => by
    rw [hT, List.map_map]; exact Finset.sum_map_toList S _
  set lip : ℚ := (T.map fun t => t.amp * ((∑ a, (t.freq a).natAbs : ℕ) : ℚ)).sum with hlip
  -- the grid size
  obtain ⟨N, hN, hN1, hN2⟩ : ∃ N : ℕ, 1 ≤ N ∧
      4 * ((certLipCount σ h : ℝ) / s + lip) / N < ζ / 4 ∧ 4 * (lip : ℝ) / N < ζ / 4 := by
    have e1 := (tendsto_const_div_atTop_nhds_zero_nat
      (4 * ((certLipCount σ h : ℝ) / s + lip))).eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))
    have e2 := (tendsto_const_div_atTop_nhds_zero_nat
      (4 * (lip : ℝ))).eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))
    obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (e1.and e2)).exists
    exact ⟨N, hN⟩
  -- the margin `kappa`
  obtain ⟨κ, hκ0, hκ1⟩ := exists_rat_btwn hζ
  -- the precision
  have ev1 : ∀ᶠ P in atTop, ∀ m : Fin d → Fin N,
      (certSqrtUp (certGridSq σ h N P m) P : ℝ) / s +
        4 * ((certLipCount σ h : ℝ) / s + lip) / N <
          (T.map fun t => (t.lower N P m : ℝ)).sum := by
    refine eventually_all.2 fun m => ?_
    have t1 := ((certSqrtUp_tendsto _ _ (certExactSq_nonneg σ h m)
      (certGridSq_tendsto σ h N m)).div_const (s : ℝ)).add_const
        (4 * ((certLipCount σ h : ℝ) / s + lip) / N)
    rw [← certFrob_grid] at t1
    have t2 : Tendsto (fun P => (T.map fun t => (t.lower N P m : ℝ)).sum) atTop
        (𝓝 (∑ k ∈ S, (effExCoeff (r k) (φ k) *
          torusPhase k (certTorus (certGridPt m))).re)) := by
      simp_rw [hTsum]
      exact tendsto_finsetSum _ fun k _ => effEx_lower_tendsto ⟨k, r k, φ k, kind k⟩ N m
    refine t1.eventually_lt t2 ?_
    linarith [hquot (certTorus (certGridPt m)), (hG (certTorus (certGridPt m))).1]
  have ev2 : ∀ᶠ P in atTop, ∀ m : Fin d → Fin N,
      (T.map fun t => (t.meanUp N P m : ℝ)).sum + 4 * (lip : ℝ) / N < 1 - κ := by
    refine eventually_all.2 fun m => ?_
    have t2 : Tendsto (fun P => (T.map fun t => (t.meanUp N P m : ℝ)).sum + 4 * (lip : ℝ) / N)
        atTop (𝓝 (∑ k ∈ S, effMeanPart (kind k) (effExCoeff (r k) (φ k)) k
          (certTorus (certGridPt m)) + 4 * (lip : ℝ) / N)) := by
      simp_rw [hTsum]
      exact (tendsto_finsetSum _ fun k _ =>
        effEx_meanUp_tendsto ⟨k, r k, φ k, kind k⟩ N m).add_const _
    refine t2.eventually (gt_mem_nhds ?_)
    linarith [hfree (certTorus (certGridPt m))]
  obtain ⟨P, hP1, hP2⟩ := (ev1.and ev2).exists
  -- the certificate
  refine ⟨⟨B, h, N, P, n, g, j, s, κ, T⟩, rfl, (effEx_check_iff _ _ _).2
    ⟨hB, ⟨hh, hN, hn, hg, hj, hs, by exact_mod_cast hκ0⟩, ?_, hpow, fun m => ?_, fun m => ?_⟩⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    exact ⟨hr k, hOK k (Finset.mem_toList.1 hk)⟩
  · have h1 := (hP1 m).le
    rw [← certCast_list_sum] at h1
    change certSqrtUp (certGridSq σ h N P m) P / s + 4 * ((certLipCount σ h : ℚ) / s + lip) / N ≤
      (T.map fun t => t.lower N P m).sum
    exact_mod_cast h1
  · have h1 := (hP2 m).le
    rw [← certCast_list_sum] at h1
    change (T.map fun t => t.meanUp N P m).sum + 4 * lip / N ≤ 1 - κ
    exact_mod_cast h1

end GelfondSarnak.Spectral
