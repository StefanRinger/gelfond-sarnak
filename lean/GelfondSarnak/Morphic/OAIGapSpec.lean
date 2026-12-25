import GelfondSarnak.Morphic.OAIPathSeq
import GelfondSarnak.Morphic.OAISpec

/-!
# A lit tree path with active ends gives a qualifying primitive specification

OAI, proof of Lemma 14.3: "Every gap contains a nonfixed prime label. Otherwise all its edge
labels are fixed and lit, so the path is fully divisible. Its nonzero total displacement is
divisible by `p`, and its edges avoid `p`. Taking extra prime `p` and the whole path as suffix
gives a qualifying specification. By Lemma 13.2, a primitive one with fixed support qualifies at
a vertex of that tree path."

For a line with signs `sg` and labels `lab`, offsets `b = pathOff h sg lab`, and its first-visit
tree `T = lineTree n b`, the tree path from `u` to `v` is listed by `RTree.pathSeq`. The tree edge
of a vertex `c ≠ 0` is the line step `c − 1`. `treeSpec u v p` is the specification along this
path with extra prime `p` and suffix the whole path (`i0 = 0`); its offsets are `b(w_j) − b(u)`
(`treeSpec_off`). `exists_primitive_of_gap`: if `p ∈ S` divides `x + b(u)` and `x + b(v)`, no
edge label on the path is divisible by `p`, every edge label on the path is lit
(`e ∣ x + b(c − 1)`) and the path has at most `L` edges, then a valid primitive specification
supported on `p` and the path primes qualifies at `x + b(w)` for a tree vertex `w`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

variable (h n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)

/-- The specification along the tree path from `u` to `v` with extra prime `p` and the whole
path as suffix. -/
def treeSpec (u v p : ℕ) : PathSpec :=
  let T := lineTree n (pathOff h sg lab)
  { m := (T.pathE u v).card
    sgn := fun i => if i < T.depth u - T.depth (T.lca u v) then !sg (T.pathChild u v i - 1)
      else sg (T.pathChild u v i - 1)
    lab := fun i => lab (T.pathChild u v i - 1)
    p := p
    i0 := 0 }

variable {h n sg lab}

/-- In the first-visit tree, the tree edge of `c ≠ 0` is the step `c − 1`:
`b(c) − b(par c) = ε_{c−1} h e_{c−1}`. -/
theorem lineTree_step {c : ℕ} (hc0 : c ≠ 0) :
    pathOff h sg lab c - pathOff h sg lab c.pred =
      oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.pred_succ, Nat.succ_sub_one, pathOff_succ]
  ring

theorem lineTree_par_off (c : ℕ) :
    pathOff h sg lab ((lineTree n (pathOff h sg lab)).par c) = pathOff h sg lab (c - 1) := by
  rw [lineTree_par, firstVisit_spec (pathOff h sg lab) (c - 1)]

theorem treeSpec_off {u v p : ℕ} (hu : u ∈ (lineTree n (pathOff h sg lab)).V)
    (hv : v ∈ (lineTree n (pathOff h sg lab)).V) :
    ∀ j ≤ ((lineTree n (pathOff h sg lab)).pathE u v).card,
      (treeSpec h n sg lab u v p).off h j =
        pathOff h sg lab ((lineTree n (pathOff h sg lab)).pathSeq u v j) - pathOff h sg lab u := by
  set T := lineTree n (pathOff h sg lab) with hT
  set b := pathOff h sg lab with hb
  have hb0 : b 0 = 0 := pathOff_zero h sg lab
  intro j
  induction j with
  | zero => intro _; rw [PathSpec.off_zero, T.pathSeq_zero]; ring
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    unfold PathSpec.off at ih' ⊢
    rw [pathOff_succ, ih']
    have hwV := T.pathSeq_mem_V hu hv (i := j) (by omega)
    have hwV' := T.pathSeq_mem_V hu hv (i := j + 1) hj
    have hc := T.pathChild_mem_pathE hu hv (i := j) (by omega)
    have hc0 : T.pathChild u v j ≠ 0 := fun h0 => T.zero_not_mem_pathE hu hv (h0 ▸ hc)
    have hstep := T.pos_pathSeq_succ (fun w => b w - b (w - 1)) hu hv (i := j) (by omega)
    rw [lineTree_pos hb0 hwV, lineTree_pos hb0 hwV'] at hstep
    have hδ : b (T.pathChild u v j) - b (T.pathChild u v j - 1) =
        oaiSgn (sg (T.pathChild u v j - 1)) * (h : ℤ) * (lab (T.pathChild u v j - 1) : ℤ) := by
      rw [← Nat.pred_eq_sub_one]
      exact lineTree_step hc0
    simp only [treeSpec]
    split_ifs at hstep ⊢ with hja
    · rw [oaiSgn_not]
      linarith
    · linarith

/-- OAI, proof of Lemma 14.3: a lit tree path with active ends and no `p`-edge yields a
qualifying primitive specification (via Lemma 13.2) at a tree vertex. -/
theorem exists_primitive_of_gap {B : ℝ} {L : ℕ} {D : Finset ℕ} (hD : ∀ i < n, lab i ∈ D)
    {u v : ℕ} (hu : u ∈ (lineTree n (pathOff h sg lab)).V)
    (hv : v ∈ (lineTree n (pathOff h sg lab)).V) (huv : u ≠ v)
    (hL : ((lineTree n (pathOff h sg lab)).pathE u v).card ≤ L) {p : ℕ} (hp : p ∈ bandSet B)
    (hpe : ∀ c ∈ (lineTree n (pathOff h sg lab)).pathE u v, ¬ p ∣ lab (c - 1)) {x : ℤ}
    (hpu : (p : ℤ) ∣ x + pathOff h sg lab u) (hpv : (p : ℤ) ∣ x + pathOff h sg lab v)
    (hlit : ∀ c ∈ (lineTree n (pathOff h sg lab)).pathE u v,
      (lab (c - 1) : ℤ) ∣ x + pathOff h sg lab (c - 1)) :
    ∃ τ : PathSpec, τ.Valid h B L D ∧ τ.Primitive h B L D ∧
      τ.supp ⊆ insert p (((lineTree n (pathOff h sg lab)).pathE u v).biUnion
        fun c => (lab (c - 1)).primeFactors) ∧
      ∃ w ∈ (lineTree n (pathOff h sg lab)).V, τ.Qual h (x + pathOff h sg lab w) := by
  set T := lineTree n (pathOff h sg lab) with hT
  set b := pathOff h sg lab with hb
  set σ := treeSpec h n sg lab u v p with hσ
  set m := (T.pathE u v).card with hm
  have hσm : σ.m = m := rfl
  have hσlab : ∀ i, σ.lab i = lab (T.pathChild u v i - 1) := fun i => rfl
  have hσp : σ.p = p := rfl
  have hoff : ∀ j ≤ m, σ.off h j = b (T.pathSeq u v j) - b u := treeSpec_off hu hv
  have hm1 : 1 ≤ m := by
    rw [hm, Nat.one_le_iff_ne_zero]
    intro h0
    exact huv ((T.pathE_eq_empty_iff hu hv).1 (Finset.card_eq_zero.1 h0))
  -- the child of step `i` is a vertex `≠ 0` of the path, hence a line step `< n`
  have hchild : ∀ i < m, T.pathChild u v i ∈ T.pathE u v ∧ T.pathChild u v i ≠ 0 ∧
      T.pathChild u v i - 1 < n := by
    intro i hi
    have hc := T.pathChild_mem_pathE hu hv hi
    have hc0 : T.pathChild u v i ≠ 0 := fun h0 => T.zero_not_mem_pathE hu hv (h0 ▸ hc)
    have hcV := T.pathE_subset_V hu hv hc
    have h3 := (mem_lineTree_V (n := n) (b := pathOff h sg lab)).1 hcV
    exact ⟨hc, hc0, by omega⟩
  have hV : σ.Valid h B L D := by
    refine ⟨hm1, hL, fun i hi => ?_, fun j hj k hk hjk => ?_, hp, fun i hi => ?_, hm1, ?_⟩
    · rw [hσlab]; exact hD _ (hchild i hi).2.2
    · rw [hoff j hj, hoff k hk] at hjk
      have h1 : b (T.pathSeq u v j) = b (T.pathSeq u v k) := by linarith
      exact T.pathSeq_injOn hu hv hj hk (lineTree_inj (T.pathSeq_mem_V hu hv hj)
        (T.pathSeq_mem_V hu hv hk) h1)
    · rw [hσlab, hσp]; exact hpe _ (hchild i hi).1
    · rw [hσp, show σ.i0 = 0 from rfl, hσm, hoff m le_rfl, hoff 0 (Nat.zero_le _), T.pathSeq_card hu hv,
        T.pathSeq_zero]
      have := dvd_sub hpv hpu
      rwa [show x + b v - (x + b u) = b v - b u - (b u - b u) by ring] at this
  have hQ : σ.Qual h (x + b u) := by
    refine ⟨hpu, fun i hi => ?_⟩
    rw [hσlab, hoff i hi.le, show x + b u + (b (T.pathSeq u v i) - b u) =
      x + b (T.pathSeq u v i) by ring]
    obtain ⟨hc, hc0, -⟩ := hchild i hi
    set c := T.pathChild u v i with hcdef
    have hl := hlit c hc
    -- the label divides `x + b(c − 1) = x + b(par c)` and `x + b(c)`
    have hlc : (lab (c - 1) : ℤ) ∣ x + b c := by
      have hst := lineTree_step (h := h) (sg := sg) (lab := lab) hc0
      rw [Nat.pred_eq_sub_one] at hst
      have : x + b c = x + b (c - 1) + oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
        rw [← hst]; ring
      rw [this]
      exact dvd_add hl (Dvd.intro_left _ rfl)
    rcases T.pathSeq_step hu hv (i := i) hi with ⟨hia, -, -⟩ | ⟨hia, -, hpar⟩
    · have : T.pathSeq u v i = c := by
        rw [hcdef]; unfold RTree.pathChild; rw [if_pos hia]
      rw [this]; exact hlc
    · have : T.pathSeq u v i = T.par c := by
        rw [hcdef, hpar]; unfold RTree.pathChild; rw [if_neg (by omega)]
      rw [this]
      have hpo : b (T.par c) = b (c - 1) := lineTree_par_off (n := n) c
      rw [hpo]
      exact hl
  obtain ⟨τ, hτV, hτP, hτS, k, hk, hτQ⟩ := exists_primitive_qual h B L D σ (x + b u) hV hQ
  refine ⟨τ, hτV, hτP, hτS.trans ?_, T.pathSeq u v k, T.pathSeq_mem_V hu hv hk, ?_⟩
  · intro q hq
    unfold PathSpec.supp at hq
    rcases Finset.mem_insert.1 hq with hq | hq
    · rw [hq]; exact Finset.mem_insert_self _ _
    · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
      rw [Finset.mem_range] at hi
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, (hchild i hi).1, hqi⟩)
  · rw [hoff k hk] at hτQ
    rwa [show x + b u + (b (T.pathSeq u v k) - b u) = x + b (T.pathSeq u v k) by ring] at hτQ

end

end GelfondSarnak.Morphic
