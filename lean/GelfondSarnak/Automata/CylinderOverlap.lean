import GelfondSarnak.Automata.CylinderSuffix

/-!
# Overlapping actual cylinders have the same minimal-image colour

The high digits of a longer cylinder are determined whenever it meets a
shorter cylinder. The lower endpoint may coincide with a cylinder wall,
so the argument uses integer quotient inequalities rather than treating
the lower endpoint as an interior point.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Set

/-- The shorter high-word quotient is determined by overlapping actual
base cylinders. The integer endpoint correction is included explicitly. -/
theorem quotient_of_lsdWordCylinders_overlap {q : ℕ} (hq : 2 ≤ q)
    (v w : List (Fin q)) (hlen : w.length ≤ v.length)
    (hoverlap : (lsdWordCylinder v ∩ lsdWordCylinder w).Nonempty) :
    lsdWordValue v / q ^ (v.length - w.length) = lsdWordValue w := by
  obtain ⟨x, hxv, hxw⟩ := hoverlap
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hV : 0 < (q : ℝ) ^ v.length := pow_pos hqpos _
  have hW : 0 < (q : ℝ) ^ w.length := pow_pos hqpos _
  have hpow : (q : ℝ) ^ v.length =
      (q : ℝ) ^ (v.length - w.length) * (q : ℝ) ^ w.length := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  have hlo := (div_lt_div_iff₀ hW hV).mp (lt_trans hxw.1 hxv.2)
  have hhi := (div_lt_div_iff₀ hV hW).mp (lt_trans hxv.1 hxw.2)
  rw [hpow] at hlo hhi
  have hlo' : (lsdWordValue w : ℝ) * (q : ℝ) ^ (v.length - w.length) <
      (lsdWordValue v : ℝ) + 1 :=
    (mul_lt_mul_iff_left₀ hW).mp (by simpa only [mul_assoc] using hlo)
  have hhi' : (lsdWordValue v : ℝ) <
      ((lsdWordValue w : ℝ) + 1) * (q : ℝ) ^ (v.length - w.length) :=
    (mul_lt_mul_iff_left₀ hW).mp (by simpa only [mul_assoc] using hhi)
  have hnatlo : lsdWordValue w * q ^ (v.length - w.length) < lsdWordValue v + 1 := by
    exact_mod_cast hlo'
  exact Nat.div_eq_of_lt_le (Nat.lt_succ_iff.mp hnatlo) (by exact_mod_cast hhi')

/-- Paper: b:finite-window. If two actual cylinders overlap, the
shorter high word is a literal suffix of the longer word. -/
theorem lsdWord_suffix_of_cylinders_overlap {q : ℕ} (hq : 2 ≤ q)
    (v w : List (Fin q)) (hlen : w.length ≤ v.length)
    (hoverlap : (lsdWordCylinder v ∩ lsdWordCylinder w).Nonempty) :
    ∃ u : List (Fin q), v = u ++ w := by
  have hdiv := quotient_of_lsdWordCylinders_overlap hq v w hlen hoverlap
  have hp : 0 < q ^ (v.length - w.length) := Nat.pow_pos (by omega)
  obtain ⟨u, hlenU, hvalU⟩ := exists_lsdWord_length_value hq (v.length - w.length)
    (lsdWordValue v % q ^ (v.length - w.length)) (Nat.mod_lt _ hp)
  refine ⟨u, ?_⟩
  apply (lsdWord_eq_of_length_value hq (u ++ w) v ?_ ?_).symm
  · rw [List.length_append, hlenU, Nat.sub_add_cancel hlen]
  · rw [lsdWordValue_append, hlenU, hvalU, ← hdiv]
    exact Nat.mod_add_div (lsdWordValue v) (q ^ (v.length - w.length))

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. The actual open cylinder colour is
well-defined: overlapping witnessing cylinders force the same minimal
image, since their common shorter high suffix is read last. -/
theorem minimalColor_eq_of_mem (hq : 2 ≤ q)
    (U V : Image (M := M)) (x : ℝ)
    (hxU : x ∈ F.minimalColor U) (hxV : x ∈ F.minimalColor V) : U = V := by
  obtain ⟨u, hu, hxu⟩ := (F.mem_minimalColor U x).mp hxU
  obtain ⟨v, hv, hxv⟩ := (F.mem_minimalColor V x).mp hxV
  rcases le_total u.length v.length with hlen | hlen
  · obtain ⟨w, hw⟩ := lsdWord_suffix_of_cylinders_overlap hq v u hlen ⟨x, hxv, hxu⟩
    have hmin : M.MinimalImage (M.image Finset.univ u) := hu.symm ▸ U.property
    have heq := M.image_prefix_minimal_suffix w u hmin
    rw [← hw, hv, hu] at heq
    exact Subtype.ext heq.symm
  · obtain ⟨w, hw⟩ := lsdWord_suffix_of_cylinders_overlap hq u v hlen ⟨x, hxu, hxv⟩
    have hmin : M.MinimalImage (M.image Finset.univ v) := hv.symm ▸ V.property
    have heq := M.image_prefix_minimal_suffix w v hmin
    rw [← hw, hu, hv] at heq
    exact Subtype.ext heq

/-- Paper: b:finite-window. Distinct actual minimum-image colours are
disjoint open sets, as required by the colour-graph argument. -/
theorem minimalColors_pairwise_disjoint (hq : 2 ≤ q) :
    Pairwise (fun U V : Image (M := M) => Disjoint (F.minimalColor U) (F.minimalColor V)) := by
  intro U V hne
  exact Set.disjoint_left.mpr fun x hxU hxV => hne (F.minimalColor_eq_of_mem hq U V x hxU hxV)

end ResetFrame
end
end GelfondSarnak.Automata
