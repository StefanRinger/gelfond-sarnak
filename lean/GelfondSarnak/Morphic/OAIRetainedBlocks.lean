import GelfondSarnak.Morphic.OAIGapClass
import GelfondSarnak.Morphic.OAIHitting

/-!
# Hitting sets and component bounds for retained lines

OAI, proof of Lemma 14.3: "If there are `t₀` edge-disjoint gaps, ... Lemma 13.7 discards this
class. Otherwise Lemma 14.2 supplies fewer than `2t₀` further cuts meeting every gap. ... Thus
activity is connected or empty on each block. Each block meets at most one whole-tree active
component, and every such component has a vertex in a block. This proves the component bound."

For a line outside `ManyGaps` (with `K` in place of `t₀`):

* `gapPairs`: the vertex pairs of all gaps of fixed primes of `S`;
* `exists_hitting_of_not_manyGaps`: a set `H` of fewer than `2K` tree vertices (edges) meets the
  path of every gap (Lemma 14.2 applied to `gapPairs`);
* `nComp_le_of_not_manyGaps`: every fixed prime of `S` has
  `M · #components ≤ |V| + M (1 + #cuts + 2K)` for `2M ≤ L + 2`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter

/-- The vertex pairs `(u, v)` spanning a gap for some fixed prime of `S`. -/
def gapPairs (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    Finset (ℕ × ℕ) :=
  ((lineTree n (pathOff h (extSgn ε) (extLab e))).V ×ˢ
      (lineTree n (pathOff h (extSgn ε) (extLab e))).V).filter fun uv =>
    ∃ p ∈ fixedSet B n (extLab e), p ∈ bandSet B ∧
      IsGap h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) (oaiSpecLen B) p x uv.1 uv.2

/-- The ends of a gap are distinct tree vertices. -/
theorem isGap_ends {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {F : Finset ℕ} {L p : ℕ} {x : ℤ}
    {u v : ℕ} (hg : IsGap h n sg lab F L p x u v) :
    u ∈ (lineTree n (pathOff h sg lab)).V ∧ v ∈ (lineTree n (pathOff h sg lab)).V ∧ u ≠ v := by
  obtain ⟨hu, hv, ⟨z, hz, hzu, hzv⟩, -⟩ := hg
  have huV := actSet_subset (h := h) (n := n) (sg := sg) (lab := lab) p x hu
  have hvV := actSet_subset (h := h) (n := n) (sg := sg) (lab := lab) p x hv
  refine ⟨huV, hvV, ?_⟩
  rintro rfl
  rw [(lineTree n (pathOff h sg lab)).pathV_self huV, Finset.mem_singleton] at hz
  exact hzu hz

/-- OAI Lemma 14.2 applied to the gaps: outside `ManyGaps`, fewer than `2K` edges meet every gap. -/
theorem exists_hitting_of_not_manyGaps (h : ℕ) (B : ℝ) (K : ℕ) {n : ℕ} {D : Finset ℕ}
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hng : ¬ ManyGaps h B K ε e x) :
    ∃ H ⊆ (lineTree n (pathOff h (extSgn ε) (extLab e))).V, H.card < 2 * K ∧
      ∀ p ∈ fixedSet B n (extLab e), p ∈ bandSet B → ∀ u v,
        IsGap h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) (oaiSpecLen B) p x u v →
        (H ∩ (lineTree n (pathOff h (extSgn ε) (extLab e))).pathE u v).Nonempty := by
  set T := lineTree n (pathOff h (extSgn ε) (extLab e)) with hT
  have hP : ∀ uv ∈ gapPairs h B ε e x, uv.1 ∈ T.V ∧ uv.2 ∈ T.V ∧ uv.1 ≠ uv.2 := by
    intro uv huv
    obtain ⟨p, -, -, hg⟩ := (Finset.mem_filter.1 huv).2
    exact isGap_ends hg
  have hdisj : ¬ ∃ 𝒬 ⊆ gapPairs h B ε e x, 𝒬.card = K ∧ (𝒬 : Set (ℕ × ℕ)).Pairwise
      fun a b => Disjoint (T.pathE a.1 a.2) (T.pathE b.1 b.2) := by
    rintro ⟨𝒬, h𝒬, hcard, hpw⟩
    apply hng
    have hmem : ∀ uv ∈ 𝒬, ∃ p ∈ fixedSet B n (extLab e), p ∈ bandSet B ∧
        IsGap h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) (oaiSpecLen B) p x uv.1 uv.2 :=
      fun uv huv => (Finset.mem_filter.1 (h𝒬 huv)).2
    let pick : Fin K → ↥𝒬 := fun k => 𝒬.equivFin.symm (Fin.cast hcard.symm k)
    have hpick : Function.Injective pick := by
      intro a b hab
      have := 𝒬.equivFin.symm.injective hab
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let prm : Fin K → ℕ := fun k => Classical.choose (hmem (pick k).1 (pick k).2)
    refine ⟨fun k => (prm k, (pick k).1.1, (pick k).1.2), fun k => ?_, fun k k' hkk' => ?_⟩
    · obtain ⟨hpF, hpS, hg⟩ := Classical.choose_spec (hmem (pick k).1 (pick k).2)
      exact ⟨hpF, hpS, hg⟩
    · have hne : (pick k).1 ≠ (pick k').1 := fun h' => hkk' (hpick (Subtype.ext h'))
      exact hpw (Finset.mem_coe.2 (pick k).2) (Finset.mem_coe.2 (pick k').2) hne
  obtain ⟨H, hHV, hHcard, hHit⟩ := T.exists_hitting_set K (gapPairs h B ε e x) hP hdisj
  refine ⟨H, hHV, hHcard, fun p hpF hpS u v hg => ?_⟩
  have hu := isGap_ends hg
  exact hHit (u, v) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu.1, hu.2.1⟩, p, hpF, hpS, hg⟩)

/-- The component bound of OAI Lemma 14.3 outside `ManyGaps`. -/
theorem nComp_le_of_not_manyGaps (h : ℕ) (B : ℝ) (K : ℕ) {n : ℕ} {D : Finset ℕ}
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hng : ¬ ManyGaps h B K ε e x) {M : ℕ}
    (hM : 0 < M) (hML : 2 * M ≤ oaiSpecLen B + 2) :
    ∀ p ∈ fixedSet B n (extLab e), p ∈ bandSet B →
      M * (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
          (actSet h n (extSgn ε) (extLab e) p x) ≤
        (lineTree n (pathOff h (extSgn ε) (extLab e))).V.card +
          M * (1 + (cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card + 2 * K) := by
  obtain ⟨H, -, hHcard, hHit⟩ := exists_hitting_of_not_manyGaps h B K ε e x hng
  intro p hpF hpS
  set Pfix := (fixedSet B n (extLab e)).filter fun q => q ∈ bandSet B
  have hmem : p ∈ Pfix := Finset.mem_filter.2 ⟨hpF, hpS⟩
  have key := nComp_actSet_le (h := h) (n := n) (sg := extSgn ε) (lab := extLab e)
    (F := fixedSet B n (extLab e)) (L := oaiSpecLen B) (x := x) (H := H) hM hML Pfix
    (fun q hq u v hg => hHit q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2 u v hg) p hmem
  calc M * (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
          (actSet h n (extSgn ε) (extLab e) p x)
      ≤ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.card +
          M * (1 + (cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card +
            H.card) := key
    _ ≤ _ := by
        have : H.card ≤ 2 * K := hHcard.le
        have := Nat.mul_le_mul_left M (Nat.add_le_add_left this
          (1 + (cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card))
        omega

end

end GelfondSarnak.Morphic
