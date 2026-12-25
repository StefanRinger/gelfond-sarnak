import GelfondSarnak.Automata.SlopeFamilyStep
import GelfondSarnak.Automata.RoundedImages
import GelfondSarnak.Automata.ControlRealization

/-!
# The edge families of the two-slope construction

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraphs "Comparison families" and
"Isolating the reference vertex": "For this edge, a digit `j` and `σ ∈ G`, one family has the two
controls `z 0 z w_σ`, `j z z w_σ` before appending the extra loops. […] For every `a ≤ n' ≤ n` and
nonempty `S` use `A = Z x_{n'-|S|}`, `P_i = 1_{i∈S} Z t`, together with the flat choice at the same
`A` with all `P_i = 0`." and "In slope-`c` units the floor and incoming carry error has absolute
value at most `2 C_0`. At a reference edge comparison, make `b` large enough for every prescribed
point, perturbed by `2 C_0/Z`, to stay inside its witnessing cylinder." and "After division by the
flat comparison an edge family gives a tuple in `𝒟` trivial on all other labels, with reference
component `I ↦ b_{n'-|S|+|I∩S|} b_{n'-|S|}^{-1}`."

* `Automaton.robust_cylinder_image`: perturbations by a fixed amount stay in the cylinder;
* `ResetFrame.slope_image_tuple_mem`: the vertex tuple of an edge family lies in the comparison
  group of the actual block inputs.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:two-slopes. Every integer within a fixed distance `E` of `q^ell y`, for a point
`y` of the open cylinder of a minimal word, has the image of that word once `ell` is large. -/
theorem robust_cylinder_image (hq : 2 ≤ q) (w : List (Fin q))
    (hw : M.MinimalImage (M.image Finset.univ w)) (y : ℝ) (hy : y ∈ lsdWordCylinder w) (E : ℝ) :
    ∃ T : ℕ, ∀ ell : ℕ, T ≤ ell → ∀ n : ℕ, |(n : ℝ) - (q : ℝ) ^ ell * y| ≤ E →
      n < q ^ ell ∧
        M.image Finset.univ (fixedLSDWord (q := q) (by omega) ell n) = M.image Finset.univ w := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  have hy' : (lsdWordValue w : ℝ) / (q : ℝ) ^ w.length < y ∧
      y < ((lsdWordValue w : ℝ) + 1) / (q : ℝ) ^ w.length := hy
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = (lsdWordValue w : ℝ) / (q : ℝ) ^ w.length := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℝ, hi = ((lsdWordValue w : ℝ) + 1) / (q : ℝ) ^ w.length := ⟨_, rfl⟩
  rw [← hlo, ← hhi] at hy'
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (y - lo) (hi - y) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by linarith [hy'.1]) (by linarith [hy'.2])
  have h2 : δ ≤ y - lo := by rw [hδdef]; exact min_le_left _ _
  have h3 : δ ≤ hi - y := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨T₁, hT₁⟩ := pow_unbounded_of_one_lt (E / δ) hq1
  refine ⟨max T₁ w.length, fun ell hell n hn => ?_⟩
  have hpow : (q : ℝ) ^ T₁ ≤ (q : ℝ) ^ ell := pow_le_pow_right₀ hq1.le (le_of_max_le_left hell)
  have hZ : 0 < (q : ℝ) ^ ell := pow_pos hq0 ell
  have hEZ : E < δ * (q : ℝ) ^ ell := by
    have h4 := (div_lt_iff₀ hδ).mp (hT₁.trans_le hpow)
    linarith
  have hnear : |(n : ℝ) / (q : ℝ) ^ ell - y| < δ := by
    have h5 : (n : ℝ) / (q : ℝ) ^ ell - y = ((n : ℝ) - (q : ℝ) ^ ell * y) / (q : ℝ) ^ ell := by
      field_simp
    rw [h5, abs_div, abs_of_pos hZ, div_lt_iff₀ hZ]
    linarith
  have hmem : ((n : ℤ) : ℝ) / (q : ℝ) ^ ell ∈ lsdWordCylinder w := by
    have h1 := abs_lt.mp hnear
    show (lsdWordValue w : ℝ) / (q : ℝ) ^ w.length < ((n : ℤ) : ℝ) / (q : ℝ) ^ ell ∧
      ((n : ℤ) : ℝ) / (q : ℝ) ^ ell < ((lsdWordValue w : ℝ) + 1) / (q : ℝ) ^ w.length
    rw [← hlo, ← hhi]
    push_cast
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨v, hvlen, hvval, hvimg⟩ := M.integer_image_of_mem_minimal_cylinder hq w ell (n : ℤ)
    (le_of_max_le_right hell) hw hmem
  have hvval' : lsdWordValue v = n := by exact_mod_cast hvval
  have hword := fixedLSDWord_eq_of_exact_value hq ell n v hvlen hvval'
  refine ⟨?_, by rw [hword, hvimg]⟩
  rw [← hvval', ← hvlen]
  exact lsdWordValue_lt hq v

end Automaton

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- Paper: b:two-slopes, b:aut-vertex-tuples. The vertex tuple of an edge family (controls
`z 0 z w_σ` and `j z z w_σ` with appended identity loops) lies in the main part of the comparison
group of the actual block inputs; the other label cancels by the flat comparison. -/
theorem slope_image_tuple_mem (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c d k b v ρ : ℕ}
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b))
    (hcut : F'.SlopeOtherCut φ c d k b v β.val ρ (fun I => (state.2.2.2 I).val))
    (hres : ∀ s, φ.u s % c = k) (hv : v < q ^ (F'.word.length + 1))
    (hinc : ∀ f i, φ.inc f i < q ^ b)
    (j : Fin q) (loop : List (Fin q)) (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (res : Bool → List (Fin q)) (hresloop : ∀ s, F.IsIdentityLoop (res s))
    (hctrl : ∀ s, φ.ctrl s = (if s then F.imageControlRight j loop
      else F.imageControlLeft ⟨0, by omega⟩ loop) ++ res s)
    (p : ℕ) (T : CubeVertex a) (images : ℕ → Image (M := M))
    (hlowlt : ∀ f I, φ.low c k f I (state.2.2.1 I).val < q ^ φ.ell)
    (himg : ∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) φ.ell
      (φ.low c k false I (state.2.2.1 I).val)) = (images (p - T.card + (T ∩ I).card)).val)
    (hflat : ∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) φ.ell
      (φ.low c k true I (state.2.2.1 I).val)) = (images (p - T.card)).val)
    {C : Type*} (actions : C → F.FramedControlGroup (fun _ : Unit => F') a)
    (select : Bool → Bool → C)
    (hsel : ∀ f s, actions (select f s) =
      F.slopeBlockAction F' hq c d b state β (φ.input hq c k b (F'.word.length + 1) v f s)) :
    vertexComparisonTuple (fun i =>
      (F.groupTransition F.baseImage (slopePadding hq (F'.word.length + 1) (c * v)) * σ) *
        F.groupTransition (images i) [j] *
        (F.groupTransition F.baseImage (slopePadding hq (F'.word.length + 1) (c * v)) * σ)⁻¹)
      p T ∈ mainChoiceComparisonGroup actions := by
  have hlead : ∀ s, φ.lead c k (q ^ (b - (F'.word.length + 1))) v s < q ^ b :=
    fun s => φ.lead_lt hq hcut.hc hcut.total hcut.hA hcut.hcl hcut.hk hv s
  apply F.image_vertex_tuple_mem_choice_group actions select ⟨0, by omega⟩ j loop
    (slopePadding hq (F'.word.length + 1) (c * v)) hloop σ hσ p T images state.1
    (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k false I (state.2.2.1 I).val))
    (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k true I (state.2.2.1 I).val))
    himg hflat
  · intro f s
    rw [hsel, F.slopeBlockAction_input F' hq φ state β f s (hlead s) (hinc f)]
    funext I
    show F.groupTransition (state.1 I) _ = F.groupTransition (state.1 I) _
    beta_reduce
    have hsp := φ.main_split hq hcut.hc hcut.total s f (state.2.2.1 I).val I (hres s)
      (φ.low c k f I (state.2.2.1 I).val) (φ.ctrl s) (φ.ctrl_length s) (hlowlt f I) rfl (v := v)
    rw [hsp.1, hctrl s]
    have hhead : ∀ V : Image (M := M), F.act V (if s then F.imageControlRight j loop
        else F.imageControlLeft ⟨0, by omega⟩ loop) = F.baseImage := by
      intro V
      cases s
      · exact (F.imageControl_outgoing ⟨0, by omega⟩ j loop hloop V).1
      · exact (F.imageControl_outgoing ⟨0, by omega⟩ j loop hloop V).2
    rw [(F.residue_control_congr (state.1 I) _ _ (res s) _ hhead (hresloop s)).1]
    cases f <;> rfl
  · exact F.slope_foreign_flat_one F' hq φ state β hcut hv hinc actions select hsel

end ResetFrame

end

end GelfondSarnak.Automata
