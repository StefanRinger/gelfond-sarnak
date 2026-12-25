import GelfondSarnak.Automata.PrimePowerRoots
import GelfondSarnak.Fourier.TentSeries
import GelfondSarnak.Fourier.TentTail
import GelfondSarnak.SpectralGap.WordTower
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Auxiliary lemmas in the form of the paper

* `tent`: `a:tent`, the Fourier coefficients of the periodic tent.
* `factorDecomposition`: `e:two-tile-cover`, the decomposition of the words of the language of a
  substitution output.
* `primePowerRoots`: `b:prime-power-root-count`, the zeros of an integer polynomial modulo a prime
  power.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.Steps

open scoped Classical

/-- `a:tent`. The Fourier coefficients of `max (0, 1 - ‖x‖/r)` are nonnegative, equal to `r` at
zero, sum to one, and have mass at most `2/(r H)` beyond `H`. -/
theorem tent {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    (∀ n : ℤ, fourierCoeff (fun x : UnitAddCircle => (Fourier.circleTent r x : ℂ)) n =
      (Fourier.tentCoefficient r n : ℂ)) ∧
    (∀ n : ℤ, 0 ≤ Fourier.tentCoefficient r n) ∧ Fourier.tentCoefficient r 0 = r ∧
    HasSum (Fourier.tentCoefficient r) 1 ∧
    ∀ H : ℕ, 1 ≤ H → ∀ T : Finset ℤ, (∀ n ∈ T, (H : ℤ) < |n|) →
      ∑ n ∈ T, Fourier.tentCoefficient r n ≤ 2 / (r * H) := by
  refine ⟨Fourier.fourierCoeff_circleTent hr hr2, Fourier.tentCoefficient_nonneg hr,
    Fourier.tentCoefficient_zero r, Fourier.hasSum_tentCoefficient_one hr hr2, ?_⟩
  exact fun H hH T hT => Fourier.sum_tent_tail_le hr H hH T fun n hn => by
    have := hT n hn
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this

/-- `b:prime-power-root-count`. The zeros modulo `p ^ v` of an integer polynomial of degree `j ≥ 1`
with leading coefficient `u` lie in at most `j` classes modulo `p ^ w`, where
`w = max (0, ⌈(v - v_p(u)) / j⌉)`. -/
theorem primePowerRoots (F : Polynomial ℤ) (hF : 1 ≤ F.natDegree) (p v : ℕ) (hp : p.Prime) :
    Nat.card {r : ZMod (p ^ ⌈((v : ℚ) - padicValInt p F.leadingCoeff) / F.natDegree⌉₊) //
      ∃ n : ℤ, (n : ZMod (p ^ ⌈((v : ℚ) - padicValInt p F.leadingCoeff) / F.natDegree⌉₊)) = r ∧
        (p : ℤ) ^ v ∣ F.eval n} ≤ F.natDegree := by
  set w : ℕ := ⌈((v : ℚ) - padicValInt p F.leadingCoeff) / F.natDegree⌉₊ with hw
  have hF0 : F.leadingCoeff ≠ 0 := by
    intro h
    rw [Polynomial.leadingCoeff_eq_zero] at h
    simp [h] at hF
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · have hs : Subsingleton (ZMod (p ^ w)) := by
      rw [h0, pow_zero]
      infer_instance
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans hF
  refine Automata.prime_power_root_classes_card_le F p v w hp h0 ?_
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := by linarith
  have hj : (0 : ℚ) < F.natDegree := by exact_mod_cast hF
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hF0), ← zpow_natCast, ← zpow_mul,
    ← zpow_sub₀ hp0.ne']
  refine zpow_lt_zpow_right₀ hp1 ?_
  have hlt : ((w - 1 : ℕ) : ℚ) < ((v : ℚ) - padicValInt p F.leadingCoeff) / F.natDegree :=
    Nat.lt_ceil.mp (by omega)
  rw [lt_div_iff₀ hj] at hlt
  have hval : padicValRat p (F.leadingCoeff : ℚ) = padicValInt p F.leadingCoeff :=
    padicValRat.of_int
  rw [hval]
  have hlt' : ((w - 1 : ℕ) : ℤ) * F.natDegree < (v : ℤ) - padicValInt p F.leadingCoeff := by
    exact_mod_cast hlt
  linarith

/-! ### Decomposition of a factor -/

section Factor

open GelfondSarnak.Spectral

variable {d b : ℕ}

/-- The concatenation of the words `outputWord σ π j c` over a list of pairs `(j, c)`. -/
def tiles (σ : Substitution (Fin d)) (π : WordOutput d b) (T : List (ℕ × Fin d)) : List (Fin b) :=
  T.flatMap fun p => outputWord σ π p.1 p.2

theorem tiles_level (σ : Substitution (Fin d)) (π : WordOutput d b) (J : ℕ) (w : List (Fin d)) :
    tiles σ π (w.map fun k => (J, k)) = w.flatMap (outputWord σ π J) := by
  simp [tiles, List.flatMap_map]

theorem tiles_append (σ : Substitution (Fin d)) (π : WordOutput d b) (T U : List (ℕ × Fin d)) :
    tiles σ π (T ++ U) = tiles σ π T ++ tiles σ π U := List.flatMap_append

theorem count_level (J j : ℕ) (w : List (Fin d)) :
    ((w.map fun k => (J, k)).filter fun p : ℕ × Fin d => p.1 = j).length =
      if J = j then w.length else 0 := by
  rw [List.filter_map, List.length_map]
  by_cases h : J = j <;> simp [h, Function.comp_def]

/-- A proper prefix of a concatenation consists of full words and a prefix of one word. -/
theorem prefix_flatMap {A B : Type*} (W : A → List B) : ∀ (L : List A) (P : List B),
    P <+: L.flatMap W → P = L.flatMap W ∨ ∃ (w : List A) (k : A) (P' : List B),
      w.length < L.length ∧ P' <+: W k ∧ P = w.flatMap W ++ P'
  | [], P, h => Or.inl (by simpa using h)
  | a :: L, P, h => by
    rw [List.flatMap_cons] at h
    rcases le_total P.length (W a).length with hl | hl
    · exact Or.inr ⟨[], a, P, by simp, List.prefix_of_prefix_length_le h
        (List.prefix_append _ _) hl, by simp⟩
    · obtain ⟨P', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) h hl
      rw [List.prefix_append_right_inj] at h
      rcases prefix_flatMap W L P' h with h | ⟨w, k, P'', hw, hk, h⟩
      · exact Or.inl (by rw [h, List.flatMap_cons])
      · exact Or.inr ⟨a :: w, k, P'', by simpa using hw, hk, by
          rw [h, List.flatMap_cons, List.append_assoc]⟩

/-- A proper suffix of a concatenation consists of a suffix of one word and full words. -/
theorem suffix_flatMap {A B : Type*} (W : A → List B) (L : List A) (P : List B)
    (h : P <:+ L.flatMap W) : P = L.flatMap W ∨ ∃ (w : List A) (k : A) (P' : List B),
      w.length < L.length ∧ P' <:+ W k ∧ P = P' ++ w.flatMap W := by
  have e : ∀ w : List A, (w.reverse.flatMap fun a => (W a).reverse) = (w.flatMap W).reverse :=
    fun w => by rw [List.reverse_flatMap]; rfl
  have h1 : P.reverse <+: L.reverse.flatMap fun a => (W a).reverse := by
    rw [e]; exact List.reverse_prefix.mpr h
  rcases prefix_flatMap _ _ _ h1 with h2 | ⟨w, k, P', hw, hk, h2⟩
  · exact Or.inl (List.reverse_injective (by rw [h2, e]))
  · refine Or.inr ⟨w.reverse, k, P'.reverse, by simpa using hw, ?_, ?_⟩
    · rw [← List.reverse_prefix, List.reverse_reverse]; exact hk
    · refine List.reverse_injective ?_
      rw [h2, List.reverse_append, List.reverse_reverse, ← e, List.reverse_reverse]

/-- An infix of a concatenation lies in one word, or it consists of a suffix of one word, full
words, and a prefix of one word; `[]` counts as such a suffix. -/
theorem infix_flatMap {A B : Type*} (W : A → List B) : ∀ (L : List A) (V : List B),
    V <:+: L.flatMap W → V = [] ∨ (∃ k, V <:+: W k) ∨ ∃ (w : List A) (k k' : A) (S P : List B),
      w.length ≤ L.length ∧ S <:+ W k ∧ P <+: W k' ∧ V = S ++ w.flatMap W ++ P
  | [], V, h => Or.inl (by simpa using h)
  | a :: L, V, h => by
    rw [List.flatMap_cons, List.infix_append_iff] at h
    rcases h with h | h | ⟨S, P, rfl, hS, hP⟩
    · exact Or.inr (Or.inl ⟨a, h⟩)
    · rcases infix_flatMap W L V h with h | h | ⟨w, k, k', S, P, hw, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨w, k, k', S, P, hw.trans (by simp), h⟩)
    · rcases prefix_flatMap W L P hP with h | ⟨w, k, P', hw, hk, h⟩
      · exact Or.inr (Or.inr ⟨L, a, a, S, [], by simp, hS, List.nil_prefix, by simp [h]⟩)
      · exact Or.inr (Or.inr ⟨w, a, k, S, P', hw.le.trans (by simp), hS, hk, by simp [h]⟩)

variable {σ : Substitution (Fin d)} {π : WordOutput d b} {q m : ℕ}

theorem prefix_tiles (hq : ∀ c, (σ c).length ≤ q) (hm : ∀ c, (π c).length ≤ m) :
    ∀ (J : ℕ) (c : Fin d) (P : List (Fin b)), P <+: outputWord σ π J c →
      ∃ (T : List (ℕ × Fin d)) (S : List (Fin b)), S.length ≤ m ∧ (∀ p ∈ T, p.1 < J) ∧
        (∀ j, (T.filter fun p => p.1 = j).length ≤ q) ∧ P = tiles σ π T ++ S := by
  intro J
  induction J with
  | zero =>
    intro c P hP
    have h : outputWord σ π 0 c = π c := by simp [outputWord]
    rw [h] at hP
    exact ⟨[], P, hP.length_le.trans (hm c), by simp, by simp, by simp [tiles]⟩
  | succ J ih =>
    intro c P hP
    rw [outputWord_succ] at hP
    rcases prefix_flatMap _ _ _ hP with h | ⟨w, k, P', hw, hk, h⟩
    · refine ⟨(σ c).map fun k => (J, k), [], by simp, ?_, fun j => ?_, ?_⟩
      · simp only [List.mem_map]
        rintro p ⟨k, -, rfl⟩
        exact Nat.lt_succ_self J
      · rw [count_level]
        split_ifs
        exacts [hq c, Nat.zero_le _]
      · rw [tiles_level, List.append_nil, h]
    · obtain ⟨T, S, hS, hT, hc, hP'⟩ := ih k P' hk
      refine ⟨(w.map fun k => (J, k)) ++ T, S, hS, ?_, fun j => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_map]
        rintro p (⟨k, -, rfl⟩ | hp)
        exacts [Nat.lt_succ_self J, (hT p hp).trans (Nat.lt_succ_self J)]
      · rw [List.filter_append, List.length_append, count_level]
        split_ifs with hj
        · subst hj
          have : (T.filter fun p => p.1 = J) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by simpa using (hT p hp).ne
          rw [this, List.length_nil, add_zero]
          exact hw.le.trans (hq c)
        · rw [zero_add]
          exact hc j
      · rw [h, hP', tiles_append, tiles_level, List.append_assoc]

theorem outputWord_reverse (σ : Substitution (Fin d)) (π : WordOutput d b) (J : ℕ) (c : Fin d) :
    outputWord (fun a => (σ a).reverse) (fun a => (π a).reverse) J c =
      (outputWord σ π J c).reverse := by
  induction J generalizing c with
  | zero => simp [outputWord]
  | succ J ih =>
    rw [outputWord_succ, outputWord_succ, List.reverse_flatMap]
    exact List.flatMap_congr fun a _ => ih a

theorem suffix_tiles (hq : ∀ c, (σ c).length ≤ q) (hm : ∀ c, (π c).length ≤ m) (J : ℕ)
    (c : Fin d) (P : List (Fin b)) (hP : P <:+ outputWord σ π J c) :
    ∃ (T : List (ℕ × Fin d)) (S : List (Fin b)), S.length ≤ m ∧ (∀ p ∈ T, p.1 < J) ∧
      (∀ j, (T.filter fun p => p.1 = j).length ≤ q) ∧ P = S ++ tiles σ π T := by
  obtain ⟨T, S, hS, hT, hc, h⟩ := prefix_tiles (σ := fun a => (σ a).reverse)
    (π := fun a => (π a).reverse) (q := q) (m := m) (by simpa using hq) (by simpa using hm) J c
    P.reverse (by rw [outputWord_reverse]; exact List.reverse_prefix.mpr hP)
  refine ⟨T.reverse, S.reverse, by simpa using hS, by simpa using hT, fun j => ?_, ?_⟩
  · rw [List.filter_reverse, List.length_reverse]
    exact hc j
  · refine List.reverse_injective ?_
    rw [h, List.reverse_append, List.reverse_reverse]
    congr 1
    unfold tiles
    rw [List.reverse_flatMap, List.reverse_reverse]
    exact List.flatMap_congr fun p _ => outputWord_reverse σ π p.1 p.2

theorem infix_tiles (hq : ∀ c, (σ c).length ≤ q) (hm : ∀ c, (π c).length ≤ m) :
    ∀ (J : ℕ) (c : Fin d) (V : List (Fin b)), V <:+: outputWord σ π J c →
      ∃ (T : List (ℕ × Fin d)) (S P : List (Fin b)), S.length ≤ m ∧ P.length ≤ m ∧
        (∀ p ∈ T, p.1 < J) ∧ (∀ j, (T.filter fun p => p.1 = j).length ≤ 2 * q) ∧
        V = S ++ tiles σ π T ++ P := by
  intro J
  induction J with
  | zero =>
    intro c V hV
    have h : outputWord σ π 0 c = π c := by simp [outputWord]
    rw [h] at hV
    exact ⟨[], V, [], hV.length_le.trans (hm c), by simp, by simp, by simp, by simp [tiles]⟩
  | succ J ih =>
    intro c V hV
    rw [outputWord_succ] at hV
    rcases infix_flatMap _ _ _ hV with h | ⟨k, h⟩ | ⟨w, k, k', S, P, hw, hS, hP, h⟩
    · exact ⟨[], [], [], by simp, by simp, by simp, by simp, by simp [h, tiles]⟩
    · obtain ⟨T, S, P, hS, hP, hT, h⟩ := ih k V h
      exact ⟨T, S, P, hS, hP, fun p hp => (hT p hp).trans (Nat.lt_succ_self J), h⟩
    · obtain ⟨T, S', hS', hT, hc, h1⟩ := suffix_tiles hq hm J k S hS
      obtain ⟨T', P', hP', hT', hc', h2⟩ := prefix_tiles hq hm J k' P hP
      refine ⟨T ++ (w.map fun k => (J, k)) ++ T', S', P', hS', hP', ?_, fun j => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_map]
        rintro p ((hp | ⟨k, -, rfl⟩) | hp)
        exacts [(hT p hp).trans (Nat.lt_succ_self J), Nat.lt_succ_self J,
          (hT' p hp).trans (Nat.lt_succ_self J)]
      · rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
          count_level]
        split_ifs with hj
        · subst hj
          have h3 : (T.filter fun p => p.1 = J) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by simpa using (hT p hp).ne
          have h4 : (T'.filter fun p => p.1 = J) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by simpa using (hT' p hp).ne
          rw [h3, h4, List.length_nil, add_zero, zero_add]
          exact (hw.trans (hq c)).trans (by omega)
        · have := hc j
          have := hc' j
          omega
      · rw [h, h1, h2, tiles_append, tiles_append, tiles_level]
        simp only [List.append_assoc]

/-- `e:two-tile-cover`. Let `W_{j,c} = outputWord σ π j c`, let `q` bound the lengths of the words
`σ c` and `m` those of the words `π c`, and let every `W_{K,c}` be longer than `H`. Every word of
length `H` in the language is a concatenation of words `W_{j,c}` with `j < K`, at most `2 q` of
them for each `j`, with a word of length at most `m` at each end. -/
theorem factorDecomposition (hσ : IsPrimitive σ) (hq : ∀ c, (σ c).length ≤ q)
    (hm : ∀ c, (π c).length ≤ m) {H K : ℕ} (hK : ∀ c, H < (outputWord σ π K c).length)
    {V : List (Fin b)} (hV : V ∈ outputLanguage σ π) (hH : V.length = H) :
    ∃ (T : List (ℕ × Fin d)) (S P : List (Fin b)), S.length ≤ m ∧ P.length ≤ m ∧
      (∀ p ∈ T, p.1 < K) ∧ (∀ j, (T.filter fun p => p.1 = j).length ≤ 2 * q) ∧
      V = S ++ (T.flatMap fun p => outputWord σ π p.1 p.2) ++ P := by
  rcases eq_or_ne V [] with h0 | h0
  · exact ⟨[], [], [], by simp, by simp, by simp, by simp, by simp [h0]⟩
  obtain ⟨B, hB0, hB⟩ := wo_primitive_mem hσ
  obtain ⟨c, c', h⟩ := wo_language_pair hB0 hB hV h0 (N := K) fun c => by
    rw [hH]; exact (hK c).le
  rw [List.infix_append_iff] at h
  rcases h with h | h | ⟨S, P, rfl, hS, hP⟩
  · exact infix_tiles hq hm K c V h
  · exact infix_tiles hq hm K c' V h
  · obtain ⟨T, S', hS', hT, hc, h1⟩ := suffix_tiles hq hm K c S hS
    obtain ⟨T', P', hP', hT', hc', h2⟩ := prefix_tiles hq hm K c' P hP
    refine ⟨T ++ T', S', P', hS', hP', ?_, fun j => ?_, ?_⟩
    · simp only [List.mem_append]
      rintro p (hp | hp)
      exacts [hT p hp, hT' p hp]
    · rw [List.filter_append, List.length_append]
      have := hc j
      have := hc' j
      omega
    · rw [h1, h2]
      change _ = S' ++ tiles σ π (T ++ T') ++ P'
      rw [tiles_append]
      simp only [List.append_assoc]

end Factor

end GelfondSarnak.MainTheorems.Steps
