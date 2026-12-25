import GelfondSarnak.SpectralGap.WordPointwise
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Order.Chebyshev

/-!
# The maximal second moment

Paper: e:maximal-second. A dyadic Rademacher--Menshov majorant `woMaj` of all prefix sums is
defined recursively; its integral is at most `(J+1)²` times the coefficient mass. It is applied to
the `d²` pair words of the level chosen for `H` and to the finitely many patterns.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Finite Parseval identity on the circle. -/
theorem wo_parseval (a : ℕ → ℂ) (N : ℕ) :
    (∫ t, ‖∑ j ∈ Finset.range N, a j * (fourier 1 t : ℂ) ^ j‖ ^ 2 ∂circleHaar) =
      ∑ j ∈ Finset.range N, ‖a j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h : ∀ t : FrequencyCircle,
      ((‖∑ j ∈ Finset.range N, a j * (fourier 1 t : ℂ) ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        a j * conj (a k) * fourier ((j : ℤ) - k) t := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← fourier_natCast_eq_pow, ← fourier_natCast_eq_pow, sub_eq_add_neg, fourier_add,
      fourier_neg, map_mul]
    ring
  simp_rw [h]
  have hint : ∀ j k : ℕ, Integrable (fun t : FrequencyCircle =>
      a j * conj (a k) * fourier ((j : ℤ) - k) t) circleHaar := fun j k =>
    (continuous_const.mul (fourier ((j : ℤ) - k)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => hint j k, Finset.sum_eq_single j]
  · rw [integral_const_mul, integral_fourier_circleHaar]
    simp [Complex.mul_conj']
  · intro k _ hk
    rw [integral_const_mul, integral_fourier_circleHaar, if_neg (by omega), mul_zero]
  · intro h; exact absurd hj h

/-- Dyadic majorant of the squares of all prefix sums of the block `[m, m + 2^J)`. -/
def woMaj (a : ℕ → ℂ) : ℕ → ℕ → ℂ → ℝ
  | 0, m, _ => ‖a m‖ ^ 2
  | J + 1, m, z => (J + 2) * ‖∑ j ∈ Finset.range (2 ^ J), a (m + j) * z ^ j‖ ^ 2 +
      (J + 2) / (J + 1) * (woMaj a J m z + woMaj a J (m + 2 ^ J) z)

theorem woMaj_nonneg (a : ℕ → ℂ) (J m : ℕ) (z : ℂ) : 0 ≤ woMaj a J m z := by
  induction J generalizing m with
  | zero => exact sq_nonneg _
  | succ J ih =>
    have h1 := ih m
    have h2 := ih (m + 2 ^ J)
    rw [woMaj]
    positivity

theorem wo_prefix_le_maj (a : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (J m n : ℕ) (hn : n ≤ 2 ^ J) :
    ‖∑ j ∈ Finset.range n, a (m + j) * z ^ j‖ ^ 2 ≤ woMaj a J m z := by
  induction J generalizing m n with
  | zero =>
    have : n = 0 ∨ n = 1 := by rw [pow_zero] at hn; omega
    rcases this with rfl | rfl
    · simpa using woMaj_nonneg a 0 m z
    · simp [woMaj]
  | succ J ih =>
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1 := woMaj_nonneg a J m z
    have h2 := woMaj_nonneg a J (m + 2 ^ J) z
    have hr : (1 : ℝ) ≤ (J + 2) / (J + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [woMaj]
    rcases le_total n (2 ^ J) with h | h
    · refine (ih m n h).trans ?_
      have h3 : 0 ≤ ((J : ℝ) + 2) * ‖∑ j ∈ Finset.range (2 ^ J), a (m + j) * z ^ j‖ ^ 2 := by
        positivity
      nlinarith
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h
      have hn' : n' ≤ 2 ^ J := by rw [pow_succ] at hn; omega
      have h4 := ih (m + 2 ^ J) n' hn'
      rw [Finset.sum_range_add]
      set p := ∑ j ∈ Finset.range (2 ^ J), a (m + j) * z ^ j
      have h5 : ∑ j ∈ Finset.range n', a (m + (2 ^ J + j)) * z ^ (2 ^ J + j) =
          z ^ 2 ^ J * ∑ j ∈ Finset.range n', a (m + 2 ^ J + j) * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add, ← add_assoc]
        ring
      rw [h5]
      set q := ∑ j ∈ Finset.range n', a (m + 2 ^ J + j) * z ^ j
      have h6 : ‖p + z ^ 2 ^ J * q‖ ≤ ‖p‖ + ‖q‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
      have h7 : (‖p‖ + ‖q‖) ^ 2 ≤ (J + 2) * ‖p‖ ^ 2 + (J + 2) / (J + 1) * ‖q‖ ^ 2 := by
        have hJ1 : (0 : ℝ) < J + 1 := by positivity
        have : (J + 2) * ‖p‖ ^ 2 + (J + 2) / (J + 1) * ‖q‖ ^ 2 - (‖p‖ + ‖q‖) ^ 2 =
            ((J + 1) * ‖p‖ - ‖q‖) ^ 2 / (J + 1) := by
          field_simp
          ring
        have h8 : 0 ≤ ((J + 1) * ‖p‖ - ‖q‖) ^ 2 / ((J : ℝ) + 1) := by positivity
        linarith
      calc _ ≤ (‖p‖ + ‖q‖) ^ 2 := by gcongr
        _ ≤ _ := h7
        _ ≤ _ := by
          gcongr
          linarith

theorem continuous_woMaj (a : ℕ → ℂ) (J m : ℕ) :
    Continuous fun t : FrequencyCircle => woMaj a J m (fourier 1 t) := by
  induction J generalizing m with
  | zero => exact continuous_const
  | succ J ih =>
    simp only [woMaj]
    exact (continuous_const.mul ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((fourier 1).continuous.pow j)).norm.pow 2)).add
      (continuous_const.mul ((ih m).add (ih (m + 2 ^ J))))

theorem wo_integrable {f : FrequencyCircle → ℝ} (hf : Continuous f) : Integrable f circleHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_woMaj_le (a : ℕ → ℂ) (J m : ℕ) :
    (∫ t, woMaj a J m (fourier 1 t) ∂circleHaar) ≤
      (J + 1) ^ 2 * ∑ j ∈ Finset.range (2 ^ J), ‖a (m + j)‖ ^ 2 := by
  induction J generalizing m with
  | zero => simp [woMaj]
  | succ J ih =>
    have h1 := ih m
    have h2 := ih (m + 2 ^ J)
    simp only [woMaj]
    have hc : Continuous fun t : FrequencyCircle =>
        ((J : ℝ) + 2) * ‖∑ j ∈ Finset.range (2 ^ J), a (m + j) * (fourier 1 t : ℂ) ^ j‖ ^ 2 :=
      continuous_const.mul ((continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((fourier 1).continuous.pow j)).norm.pow 2)
    have hc2 : Continuous fun t : FrequencyCircle => ((J : ℝ) + 2) / (J + 1) *
        (woMaj a J m (fourier 1 t) + woMaj a J (m + 2 ^ J) (fourier 1 t)) :=
      continuous_const.mul ((continuous_woMaj a J m).add (continuous_woMaj a J (m + 2 ^ J)))
    rw [integral_add (wo_integrable hc) (wo_integrable hc2),
      integral_const_mul, integral_const_mul, integral_add (wo_integrable (continuous_woMaj a J m))
      (wo_integrable (continuous_woMaj a J (m + 2 ^ J))),
      wo_parseval (fun j => a (m + j)) (2 ^ J)]
    have h3 : ∑ j ∈ Finset.range (2 ^ (J + 1)), ‖a (m + j)‖ ^ 2 =
        ∑ j ∈ Finset.range (2 ^ J), ‖a (m + j)‖ ^ 2 +
          ∑ j ∈ Finset.range (2 ^ J), ‖a (m + 2 ^ J + j)‖ ^ 2 := by
      rw [pow_succ, mul_two, Finset.sum_range_add]
      simp only [add_assoc]
    rw [h3]
    set p := ∑ j ∈ Finset.range (2 ^ J), ‖a (m + j)‖ ^ 2
    set q := ∑ j ∈ Finset.range (2 ^ J), ‖a (m + 2 ^ J + j)‖ ^ 2
    have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hJ1 : (0 : ℝ) < J + 1 := by positivity
    calc _ ≤ ((J : ℝ) + 2) * p + (J + 2) / (J + 1) * ((J + 1) ^ 2 * p + (J + 1) ^ 2 * q) := by
          gcongr
      _ = ((J : ℝ) + 2) * p + (J + 2) * (J + 1) * (p + q) := by field_simp
      _ ≤ ((J : ℝ) + 2) * (p + q) + (J + 2) * (J + 1) * (p + q) := by gcongr; linarith
      _ = _ := by push_cast; ring

/-- The indicator of the starts in `U` at which the window of length `l` is `p`. -/
def woPattern {b : ℕ} (l : ℕ) (U p : List (Fin b)) (j : ℕ) : ℂ :=
  if (U.drop j).take l = p then 1 else 0

/-- The finite set of windows of length at most `l`. -/
def woWindows (b l : ℕ) : Finset (List (Fin b)) := (List.finite_length_le (Fin b) l).toFinset

/-- Majorant of the squares of all prefix sums of the word `U`, for all local functions. -/
def woWordMaj {b : ℕ} (l J : ℕ) (U : List (Fin b)) (z : ℂ) : ℝ :=
  (woWindows b l).card * ∑ p ∈ woWindows b l, woMaj (woPattern l U p) J 0 z

theorem woWordMaj_nonneg {b : ℕ} (l J : ℕ) (U : List (Fin b)) (z : ℂ) :
    0 ≤ woWordMaj l J U z :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => woMaj_nonneg _ _ _ _)

theorem continuous_woWordMaj {b : ℕ} (l J : ℕ) (U : List (Fin b)) :
    Continuous fun t : FrequencyCircle => woWordMaj l J U (fourier 1 t) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_woMaj _ _ _)

theorem integral_woWordMaj_le {b : ℕ} (l J : ℕ) (U : List (Fin b)) :
    (∫ t, woWordMaj l J U (fourier 1 t) ∂circleHaar) ≤
      (woWindows b l).card ^ 2 * ((J + 1) ^ 2 * 2 ^ J) := by
  simp only [woWordMaj]
  rw [integral_const_mul, integral_finsetSum _ fun p _ => wo_integrable (continuous_woMaj _ _ _),
    sq, mul_assoc]
  gcongr
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
  refine (integral_woMaj_le _ J 0).trans ?_
  gcongr
  calc _ ≤ ∑ _j ∈ Finset.range (2 ^ J), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        unfold woPattern; split_ifs <;> simp
    _ = 2 ^ J := by simp

theorem woSum_prefix_le_maj {b l J : ℕ} {g : List (Fin b) → ℂ} (hg : WoLocal l g) {z : ℂ}
    (hz : ‖z‖ = 1) {U P : List (Fin b)} (hU : U.length ≤ 2 ^ J) (hP : P <+: U) :
    ‖woSum g z P‖ ≤ Real.sqrt (woWordMaj l J U z) + 2 * l := by
  obtain ⟨R, rfl⟩ := hP
  have h1 := woSum_append hg hz P R
  have hsplit : woSum g z (P ++ R) =
      ∑ j ∈ Finset.range P.length, g ((P ++ R).drop j) * z ^ j + z ^ P.length * woSum g z R := by
    rw [woSum_eq_sum, woSum_eq_sum, List.length_append, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← List.drop_drop, List.drop_left, pow_add]
    ring
  have h2 : ‖∑ j ∈ Finset.range P.length, g ((P ++ R).drop j) * z ^ j‖ ≤
      Real.sqrt (woWordMaj l J (P ++ R) z) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : ∑ j ∈ Finset.range P.length, g ((P ++ R).drop j) * z ^ j =
        ∑ p ∈ woWindows b l, g p * ∑ j ∈ Finset.range P.length,
          woPattern l (P ++ R) p (0 + j) * z ^ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (((P ++ R).drop j).take l)]
      · rw [zero_add, woPattern, if_pos rfl, one_mul, ← hg.loc]
      · intro p _ hp
        rw [zero_add, woPattern, if_neg (Ne.symm hp)]
        ring
      · intro h
        refine absurd ?_ h
        simp only [woWindows, Set.Finite.mem_toFinset, Set.mem_setOf_eq, List.length_take]
        exact min_le_left _ _
    have h4 : ‖∑ j ∈ Finset.range P.length, g ((P ++ R).drop j) * z ^ j‖ ≤
        ∑ p ∈ woWindows b l, ‖∑ j ∈ Finset.range P.length,
          woPattern l (P ++ R) p (0 + j) * z ^ j‖ := by
      rw [h3]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg.bound p)
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    unfold woWordMaj
    gcongr with p _
    refine wo_prefix_le_maj _ hz J 0 _ ?_
    rw [List.length_append] at hU
    omega
  have h5 : woSum g z P = ∑ j ∈ Finset.range P.length, g ((P ++ R).drop j) * z ^ j -
      (woSum g z (P ++ R) - (woSum g z P + z ^ P.length * woSum g z R)) := by
    rw [hsplit]; ring
  rw [h5]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

variable {d b : ℕ}

/-- Paper: e:maximal-second, with an arbitrarily small power in place of the logarithms. -/
theorem wo_second_moment {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c)
    (hπ : NontrivialOutput π) {η : ℝ} (hη : 0 < η) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Set (ℕ → ℂ), (∀ c ∈ S, WoAdmissible (outputLanguage σ π) l c) →
      ∀ H : ℕ, 1 ≤ H → (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤ C * (H : ℝ) ^ (1 + η) := by
  obtain ⟨κ, D, hD1, hκ⟩ := wo_level hθ (wo_output_pos (σ := σ) (π := π) hB hπ)
  have hD0 : 0 < D := by linarith
  set N : ℝ := 8 * (d ^ 2 * (woWindows b l).card ^ 2) + 128 * l ^ 2 with hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨N * (4 / (η * Real.log 2)) ^ 2 * (4 * D) ^ (1 + η), by positivity, ?_⟩
  intro S hS H hH
  obtain ⟨-, h2, h3, -, -⟩ := hκ H hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hDH : (1 : ℝ) ≤ D * H := by nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (D * H) by linarith)
    one_lt_two
  set W := outputWord σ π (B + κ H) with hW
  have hlen : ∀ c c', (W c ++ W c').length ≤ 2 ^ (n + 1) := fun c c' => by
    have : ((W c ++ W c').length : ℝ) ≤ 2 ^ (n + 1) := by
      rw [List.length_append]; push_cast
      linarith [h3 c, h3 c']
    exact_mod_cast this
  set R : FrequencyCircle → ℝ := fun t =>
    ∑ c, ∑ c', woWordMaj l (n + 1) (W c ++ W c') (fourier 1 t) with hR
  have hR0 : ∀ t, 0 ≤ R t := fun t =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => woWordMaj_nonneg _ _ _ _
  have hRc : Continuous R := continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_woWordMaj _ _ _
  have hpt : ∀ t, woMax S H t ≤ 2 * Real.sqrt (R t) + 8 * l := by
    intro t
    refine woMax_le (by positivity) fun c hc => ?_
    have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
    obtain ⟨V, hV, hVH, g, hg, hcomp⟩ := (hS c hc).2 H
    have hne : V ≠ [] := by rintro rfl; simp at hVH; omega
    obtain ⟨k, k', hk⟩ := wo_language_pair hB0 hB hV hne (N := B + κ H)
      (fun c => by rw [hVH]; exact h2 c)
    have h4 : woWordMaj l (n + 1) (W k ++ W k') (fourier 1 t) ≤ R t := by
      refine (Finset.single_le_sum (f := fun c' => woWordMaj l (n + 1) (W k ++ W c') (fourier 1 t))
        (fun _ _ => woWordMaj_nonneg _ _ _ _) (Finset.mem_univ k')).trans ?_
      exact Finset.single_le_sum
        (f := fun c => ∑ c', woWordMaj l (n + 1) (W c ++ W c') (fourier 1 t))
        (fun _ _ => Finset.sum_nonneg fun _ _ => woWordMaj_nonneg _ _ _ _) (Finset.mem_univ k)
    have h5 := woSum_infix hg hz (fun P hP => (woSum_prefix_le_maj hg hz (hlen k k') hP).trans
      (add_le_add (Real.sqrt_le_sqrt h4) le_rfl)) hk
    have h6 := norm_add_le (∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j -
      woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
    rw [sub_add_cancel] at h6
    have h7 := hcomp _ hz
    linarith
  have hsq : ∀ t, woMax S H t ^ 2 ≤ 8 * R t + 128 * l ^ 2 := fun t => by
    have h4 := pow_le_pow_left₀ (woMax_nonneg S H t) (hpt t) 2
    have h5 := Real.sq_sqrt (hR0 t)
    nlinarith [sq_nonneg (2 * Real.sqrt (R t) - 8 * l)]
  have hcont := continuous_woMax (fun c hc => (hS c hc).1) H
  have hRint : (∫ t, R t ∂circleHaar) ≤
      d ^ 2 * ((woWindows b l).card ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1))) := by
    simp only [hR]
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      wo_integrable (continuous_woWordMaj _ _ _)]
    simp_rw [integral_finsetSum _ fun c' _ => wo_integrable (continuous_woWordMaj _ _ _)]
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ =>
      integral_woWordMaj_le l (n + 1) _).trans (le_of_eq ?_)
    simp
    ring
  have hmain : (∫ t, woMax S H t ^ 2 ∂circleHaar) ≤
      N * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)) := by
    have hc2 : Continuous fun t => 8 * R t + 128 * (l : ℝ) ^ 2 :=
      (continuous_const.mul hRc).add continuous_const
    refine (integral_mono (wo_integrable (hcont.pow 2)) (wo_integrable hc2) hsq).trans ?_
    have hc3 : Continuous fun t => 8 * R t := continuous_const.mul hRc
    rw [integral_add (wo_integrable hc3) (integrable_const _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have hX : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1) := by
      have a1 : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      exact one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ one_le_two)
    calc _ ≤ 8 * (d ^ 2 * ((woWindows b l).card ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)))) +
          128 * l ^ 2 * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1)) := by
          have hh := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 128 * l ^ 2 by positivity)
          linarith
      _ = _ := by rw [hN]; ring
  refine hmain.trans ?_
  have hx0 : 0 < 4 * D * H := by positivity
  have h2n : (2 : ℝ) ^ (n + 1) ≤ 4 * D * H := by rw [pow_succ]; linarith
  have hnb : (n : ℝ) + 1 + 1 ≤ 4 / (η * Real.log 2) * (4 * D * H) ^ (η / 2) := by
    have h4 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * D * H) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2n
    have h5 := Real.log_le_rpow_div hx0.le (half_pos hη)
    have h6 : (n : ℝ) + 1 + 1 ≤ 2 * ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine h6.trans ?_
    push_cast at h4
    have h7 : (n : ℝ) + 1 ≤ ((4 * D * H) ^ (η / 2) / (η / 2)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    refine (mul_le_mul_of_nonneg_left h7 zero_le_two).trans (le_of_eq ?_)
    field_simp
    norm_num
  calc N * (((n : ℝ) + 1 + 1) ^ 2 * 2 ^ (n + 1))
      ≤ N * ((4 / (η * Real.log 2) * (4 * D * H) ^ (η / 2)) ^ 2 * (4 * D * H)) := by gcongr
    _ = N * (4 / (η * Real.log 2)) ^ 2 * ((4 * D * H) ^ (1 : ℝ) * (4 * D * H) ^ η) := by
        rw [mul_pow, ← Real.rpow_natCast ((4 * D * H) ^ (η / 2)), ← Real.rpow_mul hx0.le,
          Real.rpow_one, show η / 2 * ((2 : ℕ) : ℝ) = η by push_cast; ring]
        ring
    _ = _ := by
        rw [← Real.rpow_add hx0, Real.mul_rpow (by positivity) hH0.le]
        ring

end GelfondSarnak.Spectral
