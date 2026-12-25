import GelfondSarnak.SharpMaximal.LevelMajorant
import GelfondSarnak.SharpMaximal.Perron
import GelfondSarnak.SharpMaximal.Maximal

/-!
# The logarithm-free maximal second moment

Paper: e:maximal-second-sharp, first part (e:maximal-second-no-log): for every primitive
substitution and every nontrivial word output, `∫_𝕋 A_{H,l}(t)² dt ≤ C_{π,l} H`.

The paper derives this from the finite Carleson–Hunt inequality. Here it is proved without it.
By `ch_admissible_bound`, all orbit points, interval origins, tables and factors of length `H` are
dominated by `6 L ∑_{J<K} Y_J(t) + O(l K)` with the level majorants `Y_J = chLevel` and
`K = κ H` the level of `wo_level`. Parseval gives `∫ Y_J² ≤ N² C₀ θ^J`, and the weighted
Cauchy–Schwarz inequality with weights `θ^{J/2}` gives `∫ (∑_{J<K} Y_J)² ≤ N² C₀ (∑_{J<K} θ^{J/2})²
≤ C θ^K ≤ C' H`: the levels form a geometric series. Bernoulli's inequality bounds `K²` by
`θ^K / (√θ - 1)²`. All constants are chosen before `H`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open MeasureTheory
open GelfondSarnak.Spectral
open scoped BigOperators

variable {d b : ℕ}

theorem continuous_chPat (l : ℕ) (V p : List (Fin b)) :
    Continuous fun t : FrequencyCircle => chPat l V p (fourier 1 t) := by
  simp only [chPat]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((fourier 1).continuous.pow j)

theorem continuous_chLevel (σ : Substitution (Fin d)) (π : WordOutput d b) (B l J : ℕ) :
    Continuous fun t : FrequencyCircle => chLevel σ π B l J (fourier 1 t) := by
  simp only [chLevel]
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun p _ =>
    (continuous_chPat l _ p).norm

/-- Parseval for one pattern sum. -/
theorem integral_chPat_sq_le (l : ℕ) (V p : List (Fin b)) :
    (∫ t, ‖chPat l V p (fourier 1 t)‖ ^ 2 ∂circleHaar) ≤ V.length := by
  simp only [chPat]
  rw [wo_parseval (woPattern l V p) V.length]
  calc _ ≤ ∑ _j ∈ Finset.range V.length, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        unfold woPattern; split_ifs <;> simp
    _ = V.length := by simp

theorem chLevel_sq_le (σ : Substitution (Fin d)) (π : WordOutput d b) (B l J : ℕ) (z : ℂ) :
    chLevel σ π B l J z ^ 2 ≤ ((d * (woWindows b l).card : ℕ) : ℝ) *
      ∑ k, ∑ p ∈ woWindows b l, ‖chPat l (outputWord σ π (B + J) k) p z‖ ^ 2 := by
  unfold chLevel
  refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq) (by positivity)).trans
    (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  push_cast
  ring

/-- The square integral of one level majorant. -/
theorem integral_chLevel_sq_le (σ : Substitution (Fin d)) (π : WordOutput d b) (B l J : ℕ)
    {X : ℝ} (hX : ∀ k, ((outputWord σ π (B + J) k).length : ℝ) ≤ X) :
    (∫ t, chLevel σ π B l J (fourier 1 t) ^ 2 ∂circleHaar) ≤
      (((d * (woWindows b l).card : ℕ) : ℝ)) ^ 2 * X := by
  set N : ℝ := ((d * (woWindows b l).card : ℕ) : ℝ) with hN
  have hcont : ∀ k p, Continuous fun t : FrequencyCircle =>
      ‖chPat l (outputWord σ π (B + J) k) p (fourier 1 t)‖ ^ 2 := fun k p =>
    (continuous_chPat l _ p).norm.pow 2
  have hint : Integrable (fun t => N * ∑ k, ∑ p ∈ woWindows b l,
      ‖chPat l (outputWord σ π (B + J) k) p (fourier 1 t)‖ ^ 2) circleHaar :=
    wo_integrable (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun p _ => hcont k p))
  refine (integral_mono (wo_integrable ((continuous_chLevel σ π B l J).pow 2)) hint
    fun t => chLevel_sq_le σ π B l J _).trans ?_
  have h2 : ∀ k : Fin d, (∫ t, ∑ p ∈ woWindows b l,
      ‖chPat l (outputWord σ π (B + J) k) p (fourier 1 t)‖ ^ 2 ∂circleHaar) =
      ∑ p ∈ woWindows b l, ∫ t, ‖chPat l (outputWord σ π (B + J) k) p (fourier 1 t)‖ ^ 2
        ∂circleHaar := fun k =>
    integral_finsetSum _ fun p _ => wo_integrable (hcont k p)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun p _ =>
    wo_integrable (hcont k p), Finset.sum_congr rfl fun k _ => h2 k]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  calc N * ∑ k, ∑ p ∈ woWindows b l,
        ∫ t, ‖chPat l (outputWord σ π (B + J) k) p (fourier 1 t)‖ ^ 2 ∂circleHaar
      ≤ N * ∑ _k : Fin d, ∑ _p ∈ woWindows b l, X := by
        gcongr with k _ p _
        exact (integral_chPat_sq_le l _ p).trans (hX k)
    _ = N ^ 2 * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
        push_cast
        ring

/-- The square integral of the sum of the level majorants below `K`: the weighted
Cauchy–Schwarz inequality with the weights `q ^ i`, `q² = θ`. -/
theorem integral_levelSum_sq_le (σ : Substitution (Fin d)) (π : WordOutput d b) (B l : ℕ)
    {q C₀ : ℝ} (hq : 1 < q)
    (hlen : ∀ i k, ((outputWord σ π (B + i) k).length : ℝ) ≤ C₀ * (q ^ i) ^ 2) (K : ℕ) :
    (∫ t, (∑ i ∈ Finset.range K, chLevel σ π B l i (fourier 1 t)) ^ 2 ∂circleHaar) ≤
      (((d * (woWindows b l).card : ℕ) : ℝ)) ^ 2 * C₀ * (∑ i ∈ Finset.range K, q ^ i) ^ 2 := by
  set N : ℝ := ((d * (woWindows b l).card : ℕ) : ℝ) with hN
  set G : ℝ := ∑ i ∈ Finset.range K, q ^ i with hG
  have hq0 : 0 < q := by linarith
  have hpt : ∀ t : FrequencyCircle,
      (∑ i ∈ Finset.range K, chLevel σ π B l i (fourier 1 t)) ^ 2 ≤
        G * ∑ i ∈ Finset.range K, chLevel σ π B l i (fourier 1 t) ^ 2 / q ^ i := fun t => by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp
    have hGpos : 0 < G := Finset.sum_pos (fun i _ => by positivity)
      ⟨0, Finset.mem_range.mpr hK⟩
    have h := Finset.sq_sum_div_le_sum_sq_div (Finset.range K)
      (fun i => chLevel σ π B l i (fourier 1 t)) (g := fun i => q ^ i)
      (fun i _ => by positivity)
    rw [div_le_iff₀ hGpos] at h
    linarith
  have hc : ∀ i, Continuous fun t : FrequencyCircle =>
      chLevel σ π B l i (fourier 1 t) ^ 2 / q ^ i := fun i =>
    ((continuous_chLevel σ π B l i).pow 2).div_const _
  have hint : Integrable (fun t : FrequencyCircle =>
      G * ∑ i ∈ Finset.range K, chLevel σ π B l i (fourier 1 t) ^ 2 / q ^ i) circleHaar :=
    wo_integrable (continuous_const.mul (continuous_finsetSum _ fun i _ => hc i))
  refine (integral_mono (wo_integrable ((continuous_finsetSum _ fun i _ =>
    continuous_chLevel σ π B l i).pow 2)) hint hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => wo_integrable (hc i)]
  have h3 : ∀ i ∈ Finset.range K,
      (∫ t, chLevel σ π B l i (fourier 1 t) ^ 2 / q ^ i ∂circleHaar) ≤ N ^ 2 * C₀ * q ^ i :=
    fun i _ => by
      rw [integral_div, div_le_iff₀ (by positivity)]
      refine (integral_chLevel_sq_le σ π B l i (hlen i)).trans (le_of_eq ?_)
      ring
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => by positivity
  calc G * ∑ i ∈ Finset.range K, ∫ t, chLevel σ π B l i (fourier 1 t) ^ 2 / q ^ i ∂circleHaar
      ≤ G * ∑ i ∈ Finset.range K, N ^ 2 * C₀ * q ^ i := by
        gcongr with i hi
        exact h3 i hi
    _ = N ^ 2 * C₀ * G ^ 2 := by rw [← Finset.mul_sum, ← hG]; ring

/-- Paper: e:maximal-second-no-log for every family of admissible coefficient sequences. The
constant depends only on `σ`, `π`, `B` and `l`. -/
theorem ch_second_moment {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hπ : NontrivialOutput π) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Set (ℕ → ℂ), (∀ c ∈ S, WoAdmissible (outputLanguage σ π) l c) →
      ∀ H : ℕ, 1 ≤ H → (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤ C * H := by
  have hpos := wo_output_pos (σ := σ) (π := π) hB hπ
  obtain ⟨κ, D, hD1, hκ⟩ := wo_level hθ hpos
  obtain ⟨c₀, C₀, hc₀, hC₀, hlen⟩ := wo_length_bounds hθ hpos
  have hθ1 := hθ.1
  set q : ℝ := Real.sqrt θ with hq
  have hqθ : q ^ 2 = θ := Real.sq_sqrt (by linarith)
  have hq1 : 1 < q := by
    rw [hq, Real.lt_sqrt zero_le_one]
    simpa using hθ1
  have hq0 : 0 < q - 1 := by linarith
  set L : ℝ := ∑ c, ((σ c).length : ℝ) with hLdef
  set L₀ : ℝ := ∑ c, ((outputWord σ π B c).length : ℝ) with hL₀def
  have hL : ∀ c, ((σ c).length : ℝ) ≤ L := fun c =>
    Finset.single_le_sum (f := fun c => ((σ c).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  have hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀ := fun c =>
    Finset.single_le_sum (f := fun c => ((outputWord σ π B c).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hL₀0 : 0 ≤ L₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set N : ℝ := ((d * (woWindows b l).card : ℕ) : ℝ) with hN
  set β : ℝ := 12 * l * L + 6 * L₀ + 12 * l with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hlen' : ∀ i k, ((outputWord σ π (B + i) k).length : ℝ) ≤ C₀ * (q ^ i) ^ 2 :=
    fun i k => by
      rw [← pow_mul', pow_mul, hqθ]
      exact (hlen i k).2
  refine ⟨(72 * L ^ 2 * N ^ 2 * C₀ + 2 * β ^ 2) * D / (q - 1) ^ 2, by positivity,
    fun S hS H hH => ?_⟩
  obtain ⟨hK1, h2, -, h4, -⟩ := hκ H hH
  set K := κ H with hKdef
  set R : FrequencyCircle → ℝ := fun t => ∑ i ∈ Finset.range K, chLevel σ π B l i (fourier 1 t)
    with hR
  have hR0 : ∀ t, 0 ≤ R t := fun t =>
    Finset.sum_nonneg fun i _ => chLevel_nonneg σ π B l i _
  have hRc : Continuous R := continuous_finsetSum _ fun i _ => continuous_chLevel σ π B l i
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- The pointwise bound by the level majorants.
  have hpt : ∀ t, woMax S H t ≤ 6 * L * R t + β * K := fun t => by
    have hX : 0 ≤ 6 * L * R t + β * K := by
      have := hR0 t
      positivity
    refine woMax_le hX fun c hc => ?_
    refine (ch_admissible_bound hB0 hB hL0 hL₀0 hL hL₀ (hS c hc) H K h2 t).trans ?_
    have e : chPrefixMaj σ π B l K L L₀ (fourier 1 t) = L * R t + K * (L * (2 * l)) + L₀ := by
      simp only [chPrefixMaj, hR]
      rw [Finset.sum_congr rfl fun i _ => mul_add L _ _, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e]
    have h5 : (6 * L₀ + 12 * l) * 1 ≤ (6 * L₀ + 12 * l) * K :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    rw [hβ]
    nlinarith
  have hsq : ∀ t, woMax S H t ^ 2 ≤ 72 * L ^ 2 * R t ^ 2 + 2 * β ^ 2 * (K : ℝ) ^ 2 := fun t => by
    have h0 := woMax_nonneg S H t
    have h1 : woMax S H t ^ 2 ≤ (6 * L * R t + β * K) ^ 2 := pow_le_pow_left₀ h0 (hpt t) 2
    nlinarith [sq_nonneg (6 * L * R t - β * K)]
  have hcont := continuous_woMax (fun c hc => (hS c hc).1) H
  have hc1 : Continuous fun t => 72 * L ^ 2 * R t ^ 2 := continuous_const.mul (hRc.pow 2)
  have hc2 : Continuous fun t => 72 * L ^ 2 * R t ^ 2 + 2 * β ^ 2 * (K : ℝ) ^ 2 :=
    hc1.add continuous_const
  refine (integral_mono (wo_integrable (hcont.pow 2)) (wo_integrable hc2) hsq).trans ?_
  rw [integral_add (wo_integrable hc1) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  -- The geometric series of the levels.
  set X : ℝ := q ^ K / (q - 1) with hX
  have hGX : ∑ i ∈ Finset.range K, q ^ i ≤ X := by
    rw [geom_sum_eq (ne_of_gt hq1), hX]
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  have hKX : (K : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ hq0]
    have h6 := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith) K
    rw [add_sub_cancel] at h6
    linarith
  have hX2 : X ^ 2 ≤ D * H / (q - 1) ^ 2 := by
    rw [hX, div_pow, ← pow_mul', pow_mul, hqθ]
    exact div_le_div_of_nonneg_right h4 (by positivity)
  have hRint : (∫ t, R t ^ 2 ∂circleHaar) ≤ N ^ 2 * C₀ * X ^ 2 := by
    have h7 : (∫ t, R t ^ 2 ∂circleHaar) ≤
        N ^ 2 * C₀ * (∑ i ∈ Finset.range K, q ^ i) ^ 2 :=
      integral_levelSum_sq_le σ π B l hq1 hlen' K
    refine h7.trans ?_
    gcongr
  have hK2 : (K : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKX 2
  calc 72 * L ^ 2 * (∫ t, R t ^ 2 ∂circleHaar) + 2 * β ^ 2 * (K : ℝ) ^ 2
      ≤ 72 * L ^ 2 * (N ^ 2 * C₀ * X ^ 2) + 2 * β ^ 2 * X ^ 2 := by gcongr
    _ = (72 * L ^ 2 * N ^ 2 * C₀ + 2 * β ^ 2) * X ^ 2 := by ring
    _ ≤ (72 * L ^ 2 * N ^ 2 * C₀ + 2 * β ^ 2) * (D * H / (q - 1) ^ 2) := by gcongr
    _ = _ := by ring

/-- On a substitution with `σ c = [c]` for all letters both output spaces are empty. -/
theorem ch_outputSpaces_empty {σ : Substitution (Fin d)} {π : WordOutput d b}
    (hid : ∀ c, σ c = [c]) : outputSpaceTwo σ π = ∅ ∧ outputSpaceOne σ π = ∅ := by
  have hit : ∀ n c, iterateSubstitution σ n c = [c] := fun n => by
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [iterateSubstitution_succ, hid, List.flatMap_singleton, ih]
  have hw : ∀ n c, outputWord σ π n c = π c := fun n c => by
    rw [outputWord, hit, List.flatMap_singleton]
  have hlang : ∀ w ∈ outputLanguage σ π, w.length ≤ ∑ c, (π c).length := by
    rintro w ⟨n, i, h⟩
    rw [hw] at h
    exact h.length_le.trans (Finset.single_le_sum (f := fun c => (π c).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h := hlang _ (hx 0 (∑ c, (π c).length + 1))
    rw [List.length_ofFn] at h
    omega
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h := hlang _ (hx 0 (∑ c, (π c).length + 1))
    rw [List.length_ofFn] at h
    omega

theorem secondMomentBound_zero (H : ℕ) : SecondMomentBound (0 : FrequencyCircle → ℝ) 0 H := by
  refine ⟨?_, ?_⟩ <;> simp

theorem secondMomentBound_woMax {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ}
    {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, WoAdmissible (outputLanguage σ π) l c) {C : ℝ} {H : ℕ}
    (h : (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤ C * H) : SecondMomentBound (woMax S H) C H :=
  ⟨wo_integrable ((continuous_woMax (fun c hc => (hS c hc).1) H).pow 2), h⟩

/-- Paper: e:maximal-second-sharp, first part, e:maximal-second-no-log. -/
theorem maximalSecondNoLogStatement_holds : MaximalSecondNoLogStatement := by
  intro d b σ hprim π hπ l _hl
  rcases ch_perron_or_identity hprim with ⟨θ, hθ⟩ | hid
  · obtain ⟨B, hB0, hB⟩ := wo_primitive_mem hprim
    obtain ⟨C, hC0, hC⟩ := ch_second_moment hθ hB0 hB hπ l
    refine ⟨C, hC0, fun H hH => ?_⟩
    have hH1 : 1 ≤ H := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [maximalWordSumTwo_eq]
      exact secondMomentBound_woMax woFamilyTwo_admissible (hC _ woFamilyTwo_admissible H hH1)
    · rw [maximalWordSumOne_eq]
      exact secondMomentBound_woMax woFamilyOne_admissible (hC _ woFamilyOne_admissible H hH1)
    · rw [maximalIntervalSumTwo_eq]
      exact secondMomentBound_woMax chIntervalFamilyTwo_admissible
        (hC _ chIntervalFamilyTwo_admissible H hH1)
    · rw [maximalIntervalSumOne_eq]
      exact secondMomentBound_woMax chIntervalFamilyOne_admissible
        (hC _ chIntervalFamilyOne_admissible H hH1)
  · obtain ⟨hTwo, hOne⟩ := ch_outputSpaces_empty (π := π) hid
    refine ⟨0, le_rfl, fun H _ => ?_⟩
    have z1 : maximalWordSumTwo σ π H l = 0 := by
      funext t; simp [maximalWordSumTwo, hTwo]
    have z2 : maximalWordSumOne σ π H l = 0 := by
      funext t; simp [maximalWordSumOne, hOne]
    have z3 : maximalIntervalSumTwo σ π H l = 0 := by
      funext t; simp [maximalIntervalSumTwo, hTwo]
    have z4 : maximalIntervalSumOne σ π H l = 0 := by
      funext t; simp [maximalIntervalSumOne, hOne]
    rw [z1, z2, z3, z4]
    exact ⟨secondMomentBound_zero H, secondMomentBound_zero H, secondMomentBound_zero H,
      secondMomentBound_zero H⟩

end GelfondSarnak.SharpMaximal
