import GelfondSarnak.Automata.MinimalColors

/-!
# Real cylinder membership forces the actual high digit suffix

The numerical argument is exact: membership between two consecutive
base fractions determines the quotient by the lower base power. Equal
length words with equal base value are equal, so the high suffix is the
actual word, rather than a merely compatible symbolic label.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Set

/-- Equal-length actual base words are determined by their numerical value. -/
theorem lsdWord_eq_of_length_value {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (hlen : u.length = v.length)
    (hvalue : lsdWordValue u = lsdWordValue v) : u = v := by
  apply (List.map_inj_right (fun x y h => Fin.ext h)).mp
  apply Nat.ofDigits_inj_of_len_eq (show 1 < q by omega)
    (by simpa only [List.length_map] using hlen) _ _ hvalue
  · intro d hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    exact e.isLt
  · intro d hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    exact e.isLt

/-- Paper: b:finite-window. An actual integer point in a word cylinder
has exactly that high-digit quotient, once the total length is large
enough to contain the witnessing word. -/
theorem quotient_of_mem_lsdWordCylinder {q : ℕ} (hq : 2 ≤ q)
    (w : List (Fin q)) (L n : ℕ) (hlen : w.length ≤ L)
    (hx : (n : ℝ) / (q : ℝ) ^ L ∈ lsdWordCylinder w) :
    n / q ^ (L - w.length) = lsdWordValue w := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hW : 0 < (q : ℝ) ^ w.length := pow_pos hqpos _
  have hL : 0 < (q : ℝ) ^ L := pow_pos hqpos _
  have hpow : (q : ℝ) ^ L = (q : ℝ) ^ (L - w.length) * (q : ℝ) ^ w.length := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  have hxlo := (div_lt_div_iff₀ hW hL).mp hx.1
  have hxhi := (div_lt_div_iff₀ hL hW).mp hx.2
  rw [hpow] at hxlo hxhi
  have hlo : (lsdWordValue w : ℝ) * (q : ℝ) ^ (L - w.length) < (n : ℝ) :=
    (mul_lt_mul_iff_left₀ hW).mp (by simpa only [mul_assoc] using hxlo)
  have hhi : (n : ℝ) < ((lsdWordValue w : ℝ) + 1) * (q : ℝ) ^ (L - w.length) :=
    (mul_lt_mul_iff_left₀ hW).mp (by simpa only [mul_assoc] using hxhi)
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast hlo.le
  · exact_mod_cast hhi

/-- A numerical point in a cylinder is represented by that high word
with some genuine low word prefixed. Both length and value are exact. -/
theorem exists_lsdWord_prefix_of_mem_cylinder {q : ℕ} (hq : 2 ≤ q)
    (w : List (Fin q)) (L n : ℕ) (hlen : w.length ≤ L)
    (hx : (n : ℝ) / (q : ℝ) ^ L ∈ lsdWordCylinder w) :
    ∃ u : List (Fin q), u.length = L - w.length ∧
      (u ++ w).length = L ∧ lsdWordValue (u ++ w) = n := by
  have hdiv := quotient_of_mem_lsdWordCylinder hq w L n hlen hx
  have hp : 0 < q ^ (L - w.length) := Nat.pow_pos (by omega)
  obtain ⟨u, hlenU, hvalU⟩ := exists_lsdWord_length_value hq (L - w.length)
    (n % q ^ (L - w.length)) (Nat.mod_lt _ hp)
  refine ⟨u, hlenU, ?_, ?_⟩
  · rw [List.length_append, hlenU, Nat.sub_add_cancel hlen]
  · rw [lsdWordValue_append, hlenU, hvalU, ← hdiv]
    exact Nat.mod_add_div n (q ^ (L - w.length))

/-- Paper: b:finite-window. Cylinder membership determines a literal
suffix of any actual padded input word of sufficient length. -/
theorem lsdWord_suffix_of_mem_cylinder {q : ℕ} (hq : 2 ≤ q)
    (v w : List (Fin q)) (hlen : w.length ≤ v.length)
    (hx : (lsdWordValue v : ℝ) / (q : ℝ) ^ v.length ∈ lsdWordCylinder w) :
    ∃ u : List (Fin q), v = u ++ w := by
  obtain ⟨u, _, hlenU, hvalU⟩ := exists_lsdWord_prefix_of_mem_cylinder hq
    w v.length (lsdWordValue v) hlen hx
  exact ⟨u, (lsdWord_eq_of_length_value hq (u ++ w) v hlenU hvalU).symm⟩

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:finite-window. A minimum-rank high suffix forces its full
image regardless of all preceding low digits. -/
theorem image_prefix_minimal_suffix (u w : List (Fin q))
    (hmin : M.MinimalImage (M.image Finset.univ w)) :
    M.image Finset.univ (u ++ w) = M.image Finset.univ w := by
  apply Finset.eq_of_subset_of_card_le
  · rw [M.image_append]
    exact M.image_mono (Finset.subset_univ _) w
  · exact hmin.2 (u ++ w)

/-- A minimum-rank high word also forces its full image from every
minimum-rank incoming image. -/
theorem minimal_image_of_minimal_word (U : Finset S) (hU : M.MinimalImage U)
    (w : List (Fin q)) (hw : M.MinimalImage (M.image Finset.univ w)) :
    M.image U w = M.image Finset.univ w := by
  apply Finset.eq_of_subset_of_card_le (M.image_mono (Finset.subset_univ _) w)
  rw [hU.card_image M w, hU.card_eq M hw]

/-- Paper: b:finite-window. The real-cylinder witness gives the exact
minimal output image of the actual input word; no symbolic compatibility
assumption replaces the numerical digit computation. -/
theorem image_eq_of_mem_minimal_cylinder (hq : 2 ≤ q)
    (v w : List (Fin q)) (hlen : w.length ≤ v.length)
    (hw : M.MinimalImage (M.image Finset.univ w))
    (hx : (lsdWordValue v : ℝ) / (q : ℝ) ^ v.length ∈ lsdWordCylinder w) :
    M.image Finset.univ v = M.image Finset.univ w := by
  obtain ⟨u, rfl⟩ := lsdWord_suffix_of_mem_cylinder hq v w hlen hx
  exact M.image_prefix_minimal_suffix u w hw

end Automaton
end
end GelfondSarnak.Automata
