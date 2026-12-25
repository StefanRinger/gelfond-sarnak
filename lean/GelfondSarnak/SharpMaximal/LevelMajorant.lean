import GelfondSarnak.SpectralGap.WordMenshov

/-!
# Level majorants of the prefix sums of substitution words

Paper: e:maximal-second-sharp, first part (e:maximal-second-no-log), without the
Carleson–Hunt inequality. For a one-bounded local function `g` of width `l`, the local sum over a
word `V` is a combination of the pattern sums `chPat l V p z` with coefficients of modulus at most
one. A prefix of a word of level `B + K` is a union of at most `L` complete words of each level
`B + J`, `J < K`, and one prefix of a word of level `B` (e:two-tile-cover). Hence every local sum
over every factor of length `H` of the output language is bounded by `6 L ∑_{J<K} Y_J + O(l K)`,
where the level majorant `Y_J = chLevel σ π B l J z` is the sum of the moduli of the pattern sums
over the `d` complete words of level `B + J`. It does not depend on the factor, the orbit point,
the interval origin or the table.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open GelfondSarnak.Spectral
open scoped BigOperators

variable {d b : ℕ}

/-- The pattern sum `∑_{j < |V|} 1[V_{[j, j+l)} = p] z ^ j` (windows cut at the end of `V`). -/
def chPat (l : ℕ) (V p : List (Fin b)) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range V.length, woPattern l V p j * z ^ j

/-- A local sum is a combination of pattern sums with coefficients of modulus at most one. -/
theorem norm_woSum_le_chPat {l : ℕ} {g : List (Fin b) → ℂ} (hg : WoLocal l g) (z : ℂ)
    (V : List (Fin b)) : ‖woSum g z V‖ ≤ ∑ p ∈ woWindows b l, ‖chPat l V p z‖ := by
  have h3 : woSum g z V = ∑ p ∈ woWindows b l, g p * chPat l V p z := by
    rw [woSum_eq_sum]
    simp_rw [chPat, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single ((V.drop j).take l)]
    · rw [woPattern, if_pos rfl, one_mul, ← hg.loc]
    · intro p _ hp
      rw [woPattern, if_neg (Ne.symm hp)]
      ring
    · intro h
      refine absurd ?_ h
      simp only [woWindows, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.length_take]
      exact min_le_left _ _
  rw [h3]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg.bound p)

/-- The level majorant: the moduli of all pattern sums over the complete words of level `B + J`. -/
def chLevel (σ : Substitution (Fin d)) (π : WordOutput d b) (B l J : ℕ) (z : ℂ) : ℝ :=
  ∑ k, ∑ p ∈ woWindows b l, ‖chPat l (outputWord σ π (B + J) k) p z‖

theorem chLevel_nonneg (σ : Substitution (Fin d)) (π : WordOutput d b) (B l J : ℕ) (z : ℂ) :
    0 ≤ chLevel σ π B l J z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_woSum_le_chLevel {σ : Substitution (Fin d)} {π : WordOutput d b} {B l : ℕ}
    {g : List (Fin b) → ℂ} (hg : WoLocal l g) (z : ℂ) (J : ℕ) (k : Fin d) :
    ‖woSum g z (outputWord σ π (B + J) k)‖ ≤ chLevel σ π B l J z :=
  (norm_woSum_le_chPat hg z _).trans
    (Finset.single_le_sum (f := fun k => ∑ p ∈ woWindows b l,
        ‖chPat l (outputWord σ π (B + J) k) p z‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))

/-- The prefix majorant of level `B + K`. -/
def chPrefixMaj (σ : Substitution (Fin d)) (π : WordOutput d b) (B l K : ℕ) (L L₀ : ℝ)
    (z : ℂ) : ℝ :=
  ∑ i ∈ Finset.range K, L * (chLevel σ π B l i z + 2 * l) + L₀

theorem chPrefixMaj_nonneg (σ : Substitution (Fin d)) (π : WordOutput d b) (B l K : ℕ)
    {L L₀ : ℝ} (hL : 0 ≤ L) (hL₀ : 0 ≤ L₀) (z : ℂ) : 0 ≤ chPrefixMaj σ π B l K L L₀ z :=
  add_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hL (add_nonneg (chLevel_nonneg _ _ _ _ _ _) (by positivity))) hL₀

/-- Paper: e:two-tile-cover with level-dependent bounds. Every prefix of a word of level
`B + J` has local sum at most `∑_{i<J} L (Y_i + 2 l) + L₀`. -/
theorem ch_prefix_word {σ : Substitution (Fin d)} {π : WordOutput d b} {B l : ℕ}
    {g : List (Fin b) → ℂ} (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1) {L L₀ : ℝ} (hL0 : 0 ≤ L)
    (hL₀0 : 0 ≤ L₀) (hL : ∀ c, ((σ c).length : ℝ) ≤ L)
    (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀)
    (J : ℕ) (c : Fin d) (P : List (Fin b)) (hP : P <+: outputWord σ π (B + J) c) :
    ‖woSum g z P‖ ≤ chPrefixMaj σ π B l J L L₀ z := by
  induction J generalizing c P with
  | zero =>
    refine (norm_woSum_le hg hz P).trans ?_
    simp only [chPrefixMaj, Finset.range_zero, Finset.sum_empty, zero_add]
    exact (Nat.cast_le.mpr hP.length_le).trans (hL₀ c)
  | succ J ih =>
    rw [← add_assoc, outputWord_succ] at hP
    refine (woSum_prefix_flatMap hg hz _ (fun k => norm_woSum_le_chLevel hg z J k)
      (chPrefixMaj_nonneg σ π B l J hL0 hL₀0 z) (fun k P hP => ih k P hP) (σ c) P hP).trans ?_
    have h0 := chLevel_nonneg σ π B l J z
    have h1 : ((σ c).length : ℝ) * (chLevel σ π B l J z + 2 * l) ≤
        L * (chLevel σ π B l J z + 2 * l) := by
      gcongr
      exact hL c
    simp only [chPrefixMaj, Finset.sum_range_succ] at *
    linarith

/-- Paper: e:two-tile-cover. Every factor of the language which is not longer than the words of
level `B + K` has local sum at most `6 Q_K + 10 l`. -/
theorem ch_factor_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ} (hB0 : 0 < B)
    (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {l : ℕ} {g : List (Fin b) → ℂ}
    (hg : WoLocal l g) {z : ℂ} (hz : ‖z‖ = 1) {L L₀ : ℝ} (hL0 : 0 ≤ L) (hL₀0 : 0 ≤ L₀)
    (hL : ∀ c, ((σ c).length : ℝ) ≤ L) (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀)
    (K : ℕ) {V : List (Fin b)} (hV : V ∈ outputLanguage σ π)
    (hlen : ∀ c, V.length ≤ (outputWord σ π (B + K) c).length) :
    ‖woSum g z V‖ ≤ 6 * chPrefixMaj σ π B l K L L₀ z + 10 * l := by
  set Q := chPrefixMaj σ π B l K L L₀ z with hQ
  have hQ0 : 0 ≤ Q := chPrefixMaj_nonneg σ π B l K hL0 hL₀0 z
  by_cases hne : V = []
  · subst hne
    simp only [woSum, norm_zero]
    positivity
  obtain ⟨c, c', hcc⟩ := wo_language_pair hB0 hB hV hne hlen
  have hpre : ∀ k P, P <+: outputWord σ π (B + K) k → ‖woSum g z P‖ ≤ Q :=
    fun k P hP => ch_prefix_word hg hz hL0 hL₀0 hL hL₀ K k P hP
  have hpair : ∀ P, P <+: outputWord σ π (B + K) c ++ outputWord σ π (B + K) c' →
      ‖woSum g z P‖ ≤ 3 * Q + 4 * l := fun P hP => by
    have := woSum_prefix_flatMap hg hz (outputWord σ π (B + K))
      (fun k => hpre k _ (List.prefix_refl _)) hQ0 hpre [c, c'] P (by simpa using hP)
    simp only [List.length_cons, List.length_nil] at this
    push_cast at this
    linarith
  have := woSum_infix hg hz hpair hcc
  linarith

/-- The pointwise bound of the exponential sums of admissible coefficient sequences by the level
majorants. -/
theorem ch_admissible_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {B : ℕ}
    (hB0 : 0 < B) (hB : ∀ c i, i ∈ iterateSubstitution σ B c) {l : ℕ} {L L₀ : ℝ}
    (hL0 : 0 ≤ L) (hL₀0 : 0 ≤ L₀) (hL : ∀ c, ((σ c).length : ℝ) ≤ L)
    (hL₀ : ∀ c, ((outputWord σ π B c).length : ℝ) ≤ L₀) {c : ℕ → ℂ}
    (hc : WoAdmissible (outputLanguage σ π) l c) (H K : ℕ)
    (hlen : ∀ k, H ≤ (outputWord σ π (B + K) k).length) (t : FrequencyCircle) :
    ‖∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j‖ ≤
      6 * chPrefixMaj σ π B l K L L₀ (fourier 1 t) + 12 * l := by
  have hz : ‖(fourier 1 t : ℂ)‖ = 1 := Circle.norm_coe _
  obtain ⟨V, hV, hVH, g, hg, hcomp⟩ := hc.2 H
  have h5 := ch_factor_bound hB0 hB hg hz hL0 hL₀0 hL hL₀ K hV (fun k => by rw [hVH]; exact hlen k)
  have h6 := norm_add_le (∑ j ∈ Finset.range H, c j * (fourier 1 t : ℂ) ^ j -
    woSum g (fourier 1 t) V) (woSum g (fourier 1 t) V)
  rw [sub_add_cancel] at h6
  have h7 := hcomp _ hz
  linarith

end GelfondSarnak.SharpMaximal
