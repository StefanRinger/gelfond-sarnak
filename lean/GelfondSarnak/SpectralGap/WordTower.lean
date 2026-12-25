import GelfondSarnak.SpectralGap.WordSum
import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.Spectral.PerronParseval

/-!
# The tower of output words

Lengths of the words `π σ^(B+j) (c)` (`c θ^j ≤ |W_j c| ≤ C θ^j`), the two-tile covering of the
factors of the output language, and the phases of the levels.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {d b : ℕ}

theorem outputWord_add (σ : Substitution (Fin d)) (π : WordOutput d b) (n m : ℕ) (c : Fin d) :
    outputWord σ π (n + m) c = (iterateSubstitution σ m c).flatMap (outputWord σ π n) := by
  unfold outputWord
  rw [iterateSubstitution_add, substitute, List.flatMap_assoc]

theorem outputWord_succ (σ : Substitution (Fin d)) (π : WordOutput d b) (n : ℕ) (c : Fin d) :
    outputWord σ π (n + 1) c = (σ c).flatMap (outputWord σ π n) := by
  rw [outputWord_add, iterateSubstitution_one]

theorem wo_count_flatMap {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (W : A → List B) (w : List A) (j : B) :
    (w.flatMap W).count j = ∑ k, w.count k * (W k).count j := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    simp only [List.count_cons, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp

theorem wo_count_iterate (σ : Substitution (Fin d)) (n : ℕ) (i j : Fin d) :
    (iterateSubstitution σ n i).count j = (incidenceMatrix σ ^ n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, List.count_singleton]
  | succ n ih =>
    rw [iterateSubstitution_succ, wo_count_flatMap, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [ih]; rfl

theorem wo_primitive_mem {σ : Substitution (Fin d)} (h : IsPrimitive σ) :
    ∃ B : ℕ, 0 < B ∧ ∀ c i, i ∈ iterateSubstitution σ B c := by
  obtain ⟨B, hB0, hB⟩ := h
  exact ⟨B, hB0, fun c i => List.count_pos_iff.mp (by rw [wo_count_iterate]; exact hB c i)⟩

theorem wo_length_flatMap {A β : Type*} (W : A → List β) (w : List A) :
    ((w.flatMap W).length : ℝ) = weightedWordLength (fun k => ((W k).length : ℝ)) w := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, Nat.cast_add, ih, weightedWordLength]

theorem wo_weighted_mono {A : Type*} {v v' : A → ℝ} (h : ∀ a, v a ≤ v' a) (w : List A) :
    weightedWordLength v w ≤ weightedWordLength v' w := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih => exact add_le_add (h a) ih

theorem wo_output_pos {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ}
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) (hπ : NontrivialOutput π) (c : Fin d) :
    0 < (outputWord σ π B c).length := by
  obtain ⟨i, hi⟩ := hπ
  rw [List.length_pos_iff]
  intro h0
  unfold outputWord at h0
  rw [List.flatMap_eq_nil_iff] at h0
  exact hi (h0 i (hB c i))

/-- Paper: e:word-transfer. Two-sided Perron bounds of the word lengths. -/
theorem wo_length_bounds {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ)
    {π : WordOutput d b} {B : ℕ} (hpos : ∀ c, 0 < (outputWord σ π B c).length) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ j c, c₀ * θ ^ j ≤ ((outputWord σ π (B + j) c).length : ℝ) ∧
      ((outputWord σ π (B + j) c).length : ℝ) ≤ C₀ * θ ^ j := by
  obtain ⟨h1, v, hv, heig⟩ := hθ
  rcases isEmpty_or_nonempty (Fin d) with he | hne
  · exact ⟨1, 1, one_pos, one_pos, fun j c => he.elim c⟩
  obtain ⟨a₀⟩ := hne
  set R : ℝ := ∑ j, (v j)⁻¹ with hR
  set V : ℝ := ∑ j, v j with hV
  set u : Fin d → ℝ := fun k => ((outputWord σ π B k).length : ℝ) with hu
  set U : ℝ := ∑ j, u j with hU
  have hRpos : 0 < R := Finset.sum_pos (fun j _ => inv_pos.mpr (hv j)) ⟨a₀, Finset.mem_univ _⟩
  have hVpos : 0 < V := Finset.sum_pos (fun j _ => hv j) ⟨a₀, Finset.mem_univ _⟩
  have hu1 : ∀ k, 1 ≤ u k := fun k => by
    have := hpos k
    simp only [hu]
    exact_mod_cast this
  have hUpos : 0 < U := Finset.sum_pos (fun j _ => one_pos.trans_le (hu1 j)) ⟨a₀, Finset.mem_univ _⟩
  have hvV : ∀ k, v k ≤ V := fun k =>
    Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ k)
  have hRv : ∀ k, 1 ≤ R * v k := reciprocal_weight_sum_mul_ge_one v hv
  have huU : ∀ k, u k ≤ U := fun k =>
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hu1 j)) (Finset.mem_univ k)
  have hθ0 : 0 < θ := one_pos.trans h1
  refine ⟨V⁻¹ * R⁻¹, U * R * V, by positivity, by positivity, fun j c => ?_⟩
  have hlen : ((outputWord σ π (B + j) c).length : ℝ) =
      weightedWordLength u (iterateSubstitution σ j c) := by
    rw [outputWord_add, wo_length_flatMap]
  have hP : 0 < θ ^ j := pow_pos hθ0 j
  have hw := weightedWordLength_iterate σ θ v heig j c
  rw [hlen]
  constructor
  · have h2 : weightedWordLength (fun a => V⁻¹ * v a) (iterateSubstitution σ j c) ≤
        weightedWordLength u (iterateSubstitution σ j c) :=
      wo_weighted_mono (fun a => by
        have : V⁻¹ * v a ≤ 1 := by
          rw [inv_mul_le_iff₀ hVpos, mul_one]; exact hvV a
        exact this.trans (hu1 a)) _
    rw [weightedWordLength_smul, hw] at h2
    refine le_trans ?_ h2
    have h3 : R⁻¹ ≤ v c := by
      rw [inv_le_iff_one_le_mul₀ hRpos, mul_comm]; exact hRv c
    calc V⁻¹ * R⁻¹ * θ ^ j ≤ V⁻¹ * v c * θ ^ j := by gcongr
      _ = V⁻¹ * (θ ^ j * v c) := by ring
  · have h2 : weightedWordLength u (iterateSubstitution σ j c) ≤
        weightedWordLength (fun a => U * R * v a) (iterateSubstitution σ j c) :=
      wo_weighted_mono (fun a => by
        calc u a ≤ U * 1 := by rw [mul_one]; exact huU a
          _ ≤ U * (R * v a) := by gcongr; exact hRv a
          _ = U * R * v a := by ring) _
    rw [weightedWordLength_smul, hw] at h2
    refine h2.trans ?_
    calc U * R * (θ ^ j * v c) = U * R * v c * θ ^ j := by ring
      _ ≤ U * R * V * θ ^ j := by gcongr; exact hvV c

theorem wo_infix_flatMap {A β : Type*} {a : A} {w : List A} (h : a ∈ w) (W : A → List β) :
    W a <:+: w.flatMap W := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem h
  exact ⟨x.flatMap W, y.flatMap W, by simp⟩

/-- Primitivity: every factor of the language occurs at arbitrarily high levels. -/
theorem wo_language_high {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {V : List (Fin b)} (hV : V ∈ outputLanguage σ π)
    (N : ℕ) : ∃ n i, N ≤ n ∧ V <:+: outputWord σ π n i := by
  induction N with
  | zero => obtain ⟨n, i, h⟩ := hV; exact ⟨n, i, Nat.zero_le _, h⟩
  | succ N ih =>
    obtain ⟨n, i, hn, h⟩ := ih
    refine ⟨n + B, i, by omega, h.trans ?_⟩
    rw [outputWord_add]
    exact wo_infix_flatMap (hB i i) (outputWord σ π n)

/-- Paper: e:two-tile-cover. Every nonempty factor not longer than the words of level `N`
occurs in a pair of words of level `N`. -/
theorem wo_language_pair {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {V : List (Fin b)} (hV : V ∈ outputLanguage σ π)
    (hne : V ≠ []) {N : ℕ} (hN : ∀ c, V.length ≤ (outputWord σ π N c).length) :
    ∃ c c', V <:+: outputWord σ π N c ++ outputWord σ π N c' := by
  obtain ⟨n, i, hn, h⟩ := wo_language_high hB0 hB hV N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [outputWord_add] at h
  exact wo_two_tiles _ hne hN _ h

/-- The phases of level `n` are the orbit of the length column of level `0`. -/
theorem wo_phase (σ : Substitution (Fin d)) (π : WordOutput d b) (B j : ℕ) (t : FrequencyCircle)
    (k : Fin d) :
    (fourier 1 t : ℂ) ^ (outputWord σ π (B + j) k).length =
      fourier 1 (((incidenceTorusAction σ)^[j]
        (fun k => (outputWord σ π B k).length • t)) k) := by
  rw [← fourier_natCast_eq_pow, ← fourier_one_nsmul]
  congr 1
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', incidenceTorusAction, ← add_assoc, outputWord_succ]
    simp_rw [← ih]
    have hl : ((σ k).flatMap (outputWord σ π (B + j))).length =
        ∑ i, incidenceMatrix σ k i * (outputWord σ π (B + j) i).length := by
      unfold incidenceMatrix
      induction σ k with
      | nil => simp
      | cons a w ih' =>
        rw [List.flatMap_cons, List.length_append, ih']
        simp only [List.count_cons, add_mul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        simp
    rw [hl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

end GelfondSarnak.Spectral
