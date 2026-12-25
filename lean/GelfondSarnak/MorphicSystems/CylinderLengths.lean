import GelfondSarnak.MorphicSystems.ErasureFull
import GelfondSarnak.Morphic.CylinderRecodingProof

/-!
# `d:cylinder-recoding` with lengths and polynomial bounds

Paper, sections/morphic-cylinder-recoding (Lemma "Cylinders and position residues"). Proof of
the paper: "On legal source tuples `v = a_0 ⋯ a_{w−1}` define
`σ̂(v) = (σ(v)_{[r,r+w)})_{0≤r<|σ(a_0)|}`, `π̂(v) = (f(π(v)_{[r,r+w)}))_{0≤r<|π(a_0)|}`. [...] Its
length is therefore exactly `|πσ^j(a_0)|` [...] Since `M^j u` is eventually periodic modulo `q`,
replace the output by `πσ^b` and the substitution by a period power so that `Mu ≡ u (mod q)`. For
`σ(a) = a_1 ⋯ a_k` define `σ̃(a,r) = (a_i, r + ∑_{h<i} u_{a_h})`. In `π̃(a,r)` decorate output
slot `j` by `r+j`. [...] Underlying words and lengths are unchanged; the level change `j ↦ b+ej`
preserves each polynomial upper bound and its degree."

The two operations are done separately here (the combined existence form is
`Morphic.cylinderRecoding_holds`). The maps are defined on all tuples (resp. all pairs), and the
first-letter map `v ↦ v_0` (resp. `(a, r) ↦ a`) satisfies `σ̂(v) ↦ σ(v_0)` letterwise and
`|π̂(v)| = |π(v_0)|`; this gives the length equality for every letter (`completeLength_of_fst`).

Copied with a new form (origin `Morphic/CylinderRecodingProof.lean`):
* `labPres`, `labPres_word`: the presentation built in the proof of
  `Morphic.exists_presentation_of_labelling`, as an explicit definition;
* `exists_congruent_powShift`: `Morphic.MorphicPresentation.exists_congruent_presentation` with the
  explicit presentation `P.powShift b e he`;
* the window computations in `cylinderLengths_holds`, `residueLengths_holds` follow the proof of
  `Morphic.cylinderRecoding_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

noncomputable section

open Filter GelfondSarnak.Morphic GelfondSarnak.Morphic.MorphicPresentation

/-! ### The presentation of a labelling, explicitly -/

section Labelling

variable {P : MorphicPresentation}

theorem lab_iter (h : P.Nonerasing) {Λ : Type} (lab : ℕ → Λ) (σ' : Λ → List Λ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i)) (k : ℕ) :
    (substWord σ')^[k] [lab 0] = (List.range (P.iter k).length).map lab := by
  have hS := fun n => flatMap_range_eq_map_range (fun m => σ' (lab m)) lab
      (fun m => (P.subst (P.srcFix m)).length) P.substLen (by simp [substLen]) substLen_succ hσ n
  have hlen : ∀ k, P.substLen (P.iter k).length = (P.iter (k + 1)).length := by
    intro k
    have e : P.iter (k + 1) = (P.iter k).flatMap P.subst := by
      show (substWord P.subst)^[k + 1] [P.start] = _
      rw [Function.iterate_succ_apply']
      rfl
    rw [e, substLen]
    conv_rhs => rw [iter_eq_map h k]
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, substWord, List.flatMap_map, hS, hlen]

theorem lab_out (h : P.Nonerasing) {Λ : Type} (lab : ℕ → Λ) (σ' : Λ → List Λ)
    (π' : Λ → List ℂ) (obs : ℕ → ℂ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i))
    (hπ : ∀ m, π' (lab m) = (List.range (P.out (P.srcFix m)).length).map
      fun j => obs (P.outLen m + j)) (k : ℕ) :
    ((substWord σ')^[k] [lab 0]).flatMap π' = (List.range (P.outWord k).length).map obs := by
  have hT := fun n => flatMap_range_eq_map_range (fun m => π' (lab m)) obs
      (fun m => (P.out (P.srcFix m)).length) P.outLen (by simp [outLen]) outLen_succ hπ n
  have hlenT : ∀ k, P.outLen (P.iter k).length = (P.outWord k).length := by
    intro k
    rw [outLen, outWord]
    conv_rhs => rw [iter_eq_map h k]
  rw [lab_iter h lab σ' hσ, List.flatMap_map, hT, hlenT]

theorem lab_start (h : P.Nonerasing) {Λ : Type} (lab : ℕ → Λ) (σ' : Λ → List Λ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i)) :
    σ' (lab 0) = lab 0 :: ((List.range ((P.subst (P.srcFix 0)).length - 1)).map
      fun i => lab (P.substLen 0 + (i + 1))) := by
  have hpos : 1 ≤ (P.subst (P.srcFix 0)).length := List.length_pos_of_ne_nil (h.1 _)
  rw [hσ 0]
  conv_lhs => rw [show (P.subst (P.srcFix 0)).length =
    ((P.subst (P.srcFix 0)).length - 1) + 1 by omega]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h0 : P.substLen 0 = 0 := by simp [substLen]
  rw [h0]
  rfl

/-- The presentation of a compatible labelling (explicit form of the construction in the proof of
`Morphic.exists_presentation_of_labelling`). -/
def labPres (h : P.Nonerasing) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (lab : ℕ → Λ)
    (σ' : Λ → List Λ) (π' : Λ → List ℂ) (obs : ℕ → ℂ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i))
    (hπ : ∀ m, π' (lab m) = (List.range (P.out (P.srcFix m)).length).map
      fun j => obs (P.outLen m + j)) : MorphicPresentation where
  Letter := Λ
  subst := σ'
  out := π'
  start := lab 0
  tail := (List.range ((P.subst (P.srcFix 0)).length - 1)).map fun i => lab (P.substLen 0 + (i + 1))
  subst_start := lab_start h lab σ' hσ
  unbounded := by
    refine P.unbounded.congr fun k => ?_
    show (P.outWord k).length = (((substWord σ')^[k] [lab 0]).flatMap π').length
    rw [lab_out h lab σ' π' obs hσ hπ]
    simp

theorem labPres_word (h : P.Nonerasing) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (lab : ℕ → Λ)
    (σ' : Λ → List Λ) (π' : Λ → List ℂ) (obs : ℕ → ℂ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i))
    (hπ : ∀ m, π' (lab m) = (List.range (P.out (P.srcFix m)).length).map
      fun j => obs (P.outLen m + j)) (n : ℕ) :
    (labPres h lab σ' π' obs hσ hπ).word n = obs n := by
  obtain ⟨k, hk⟩ := MorphicPresentation.exists_outWord_length_gt (labPres h lab σ' π' obs hσ hπ) n
  rw [MorphicPresentation.word_eq_getD _ hk]
  have hk' : n < (((substWord σ')^[k] [lab 0]).flatMap π').length := hk
  show (((substWord σ')^[k] [lab 0]).flatMap π').getD n 0 = obs n
  rw [List.getD_eq_getElem _ _ hk']
  simp only [lab_out h lab σ' π' obs hσ hπ, List.getElem_map, List.getElem_range]

end Labelling

/-! ### Lengths through a first-letter map -/

theorem completeLength_of_fst {P P' : MorphicPresentation} (g : P'.Letter → P.Letter)
    (hσ : ∀ z, (P'.subst z).map g = P.subst (g z))
    (hπ : ∀ z, (P'.out z).length = (P.out (g z)).length) (j : ℕ) (z : P'.Letter) :
    completeLength P' j z = completeLength P j (g z) := by
  have hiter : ∀ j z, (P'.letterIter j z).map g = P.letterIter j (g z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [letterIter_succ_eq_flatMap, letterIter_succ_eq_flatMap, List.map_flatMap, ← hσ z,
        List.flatMap_map]
      exact congrArg (fun F => List.flatMap F (P'.subst z)) (funext ih)
  unfold completeLength
  rw [List.length_flatMap, List.length_flatMap, ← hiter j z, List.map_map]
  congr 1
  exact List.map_congr_left fun u _ => by simp [hπ u]

theorem srcFix_zero (P : MorphicPresentation) : P.srcFix 0 = P.start := by
  simp [MorphicPresentation.srcFix, MorphicPresentation.iter]

theorem out_srcFix_eq {P : MorphicPresentation} (h : P.Nonerasing) (m : ℕ) :
    P.out (P.srcFix m) = (List.range (P.out (P.srcFix m)).length).map
      fun i => P.word (P.outLen m + i) := by
  have := out_window h m 1
  simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.add_zero] at this
  rw [this, outLen_succ, Nat.add_sub_cancel_left]
  simp

theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun r => l.getD r d) = l := by
  refine List.ext_getElem (by simp) fun r h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]

/-! ### The cylinder part -/

/-- Paper: d:cylinder-recoding, cylinder part with the length clause and the polynomial
bounds. -/
theorem cylinderLengths_holds : CylinderLengthsStatement := by
  intro P h L f
  set ext : (Fin (L + 1) → P.Letter) → ℕ → P.Letter :=
    fun v i => if hi : i < L + 1 then v ⟨i, hi⟩ else P.start with hext
  set lab : ℕ → (Fin (L + 1) → P.Letter) := fun m i => P.srcFix (m + i) with hlab
  set σ' : (Fin (L + 1) → P.Letter) → List (Fin (L + 1) → P.Letter) := fun v =>
    (List.range (P.subst (v 0)).length).map fun r =>
      fun i : Fin (L + 1) =>
        (((List.range (L + 1)).map (ext v)).flatMap P.subst).getD (r + i) P.start with hσ'
  set π' : (Fin (L + 1) → P.Letter) → List ℂ := fun v =>
    (List.range (P.out (v 0)).length).map fun j =>
      f (fun i : Fin L => (((List.range (L + 1)).map (ext v)).flatMap P.out).getD (j + i) 0)
    with hπ'
  set obs : ℕ → ℂ := fun n => f (fun i => P.word (n + i)) with hobs
  have hext_lab : ∀ m, (List.range (L + 1)).map (ext (lab m)) =
      ((List.range (L + 1)).map (m + ·)).map P.srcFix := by
    intro m
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < L + 1 := List.mem_range.mp hi
    simp only [hext, hlab, hi', ↓reduceDIte, Function.comp_apply]
  have hGpos : ∀ l, 1 ≤ (P.subst (P.srcFix l)).length :=
    fun l => List.length_pos_of_ne_nil (h.1 _)
  have hHpos : ∀ l, 1 ≤ (P.out (P.srcFix l)).length :=
    fun l => List.length_pos_of_ne_nil (h.2 _)
  have h0 : ∀ m, lab m 0 = P.srcFix m := fun m => by simp [hlab]
  have hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i) := by
    intro m
    simp only [hσ', h0]
    refine List.map_congr_left fun r hr => ?_
    have hr' : r < (P.subst (P.srcFix m)).length := List.mem_range.mp hr
    funext i
    have hL := length_flatMap_range_shift_ge (fun l => P.subst (P.srcFix l)) hGpos m (L + 1)
      (by omega)
    rw [subst_window h m (L + 1), List.length_map, List.length_range] at hL
    have hlt : r + i < P.substLen (m + (L + 1)) - P.substLen m := by
      have := i.2; omega
    show (((List.range (L + 1)).map (ext (lab m))).flatMap P.subst).getD (r + i) P.start =
      P.srcFix (P.substLen m + r + i)
    rw [hext_lab m, List.flatMap_map, subst_window h m (L + 1),
      List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range,
      add_assoc]
  have hπ : ∀ m, π' (lab m) = (List.range (P.out (P.srcFix m)).length).map
      fun j => obs (P.outLen m + j) := by
    intro m
    simp only [hπ', h0]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < (P.out (P.srcFix m)).length := List.mem_range.mp hj
    have hL := length_flatMap_range_shift_ge (fun l => P.out (P.srcFix l)) hHpos m (L + 1)
      (by omega)
    rw [out_window h m (L + 1), List.length_map, List.length_range] at hL
    rw [hobs]
    congr 1
    funext i
    have hlt : j + i < P.outLen (m + (L + 1)) - P.outLen m := by have := i.2; omega
    rw [hext_lab m, List.flatMap_map, out_window h m (L + 1),
      List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range,
      add_assoc]
  -- the first-letter map
  have hfst : ∀ v : Fin (L + 1) → P.Letter, (σ' v).map (fun u => u 0) = P.subst (v 0) := by
    intro v
    obtain ⟨t, ht⟩ : ∃ t, ((List.range (L + 1)).map (ext v)).flatMap P.subst =
        P.subst (v 0) ++ t := by
      refine ⟨((List.range L).map fun i => ext v (i + 1)).flatMap P.subst, ?_⟩
      rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
      have e0 : ext v 0 = v 0 := by simp [hext]
      rw [e0]
      rfl
    simp only [hσ', List.map_map]
    refine List.ext_getElem (by simp) fun r h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Fin.val_zero, add_zero,
      ht]
    have hr : r < (P.subst (v 0)).length := by simpa using h1
    rw [List.getD_append _ _ _ _ hr, List.getD_eq_getElem _ _ hr]
  have hlenπ : ∀ v : Fin (L + 1) → P.Letter, (π' v).length = (P.out (v 0)).length := by
    intro v; simp [hπ']
  set P' := labPres h lab σ' π' obs hσ hπ with hP'
  have hlen : ∀ (j : ℕ) (a : P'.Letter), completeLength P' j a = completeLength P j (a 0) :=
    completeLength_of_fst (P' := P') (fun u => u 0) hfst hlenπ
  refine ⟨P', ⟨fun v => ?_, fun v => ?_⟩, fun n => labPres_word h lab σ' π' obs hσ hπ n,
    ⟨L, id, Function.injective_id, ?_, hlen⟩, ?_⟩
  · show σ' v ≠ []
    refine List.ne_nil_of_length_pos ?_
    simpa [hσ'] using List.length_pos_of_ne_nil (h.1 (v 0))
  · show π' v ≠ []
    refine List.ne_nil_of_length_pos ?_
    rw [hlenπ v]
    exact List.length_pos_of_ne_nil (h.2 (v 0))
  · show lab 0 0 = P.start
    rw [h0, srcFix_zero]
  · rintro d ⟨C, hC⟩
    exact ⟨C, fun j a => by rw [hlen j a]; exact hC j (a 0)⟩

/-! ### The residue part -/

theorem powShift_letterIter_out (P : MorphicPresentation) (b e j : ℕ) (a : P.Letter) :
    ((substWord fun a => P.letterIter e a)^[j] [a]).flatMap
        (fun a => (P.letterIter b a).flatMap P.out) = (P.letterIter (b + e * j) a).flatMap P.out := by
  rw [P.iterate_substWord_pow, ← List.flatMap_assoc]
  show (((substWord P.subst)^[e * j] [a]).flatMap
    fun c => (substWord P.subst)^[b] [c]).flatMap P.out = _
  rw [← iterate_substWord_add_single]
  rfl

theorem completeLength_powShift (P : MorphicPresentation) (b e : ℕ) (he : 1 ≤ e) (j : ℕ)
    (a : P.Letter) : completeLength (P.powShift b e he) j a = completeLength P (b + e * j) a :=
  congrArg List.length (powShift_letterIter_out P b e j a)

/-- `Morphic.MorphicPresentation.exists_congruent_presentation` with the explicit presentation
`P.powShift b e he` (copied proof). -/
theorem exists_congruent_powShift (P : MorphicPresentation) (q : ℕ) (hq : 1 ≤ q) :
    ∃ (b e : ℕ) (he : 1 ≤ e), ∀ a : P.Letter,
      (((P.powShift b e he).subst a).flatMap (P.powShift b e he).out).length % q =
        ((P.powShift b e he).out a).length % q := by
  set Ψ : (P.Letter → Fin q) → (P.Letter → Fin q) := fun f a =>
    ⟨(((P.subst a).map fun c => (f c : ℕ)).sum) % q, Nat.mod_lt _ (by omega)⟩ with hΨ
  set x0 : P.Letter → Fin q := fun a => ⟨(P.out a).length % q, Nat.mod_lt _ (by omega)⟩ with hx0
  have hval : ∀ k a, ((Ψ^[k] x0) a : ℕ) = ((P.letterIter k a).flatMap P.out).length % q := by
    intro k
    induction k with
    | zero => intro a; simp [hx0, letterIter]
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply']
      show (((P.subst a).map fun c => ((Ψ^[k] x0) c : ℕ)).sum) % q = _
      simp only [ih]
      rw [letterIter_succ_eq_flatMap, List.flatMap_assoc, List.length_flatMap, ← sum_map_mod]
  obtain ⟨b, e, he, hper⟩ := exists_iterate_periodic Ψ x0
  refine ⟨b, e, he, fun (a : P.Letter) => ?_⟩
  have h1 := congrFun (hper 1 0) a
  rw [Nat.add_zero, mul_one] at h1
  have h2 := hval (b + e) a
  rw [h1, hval b a] at h2
  show ((P.letterIter e a).flatMap fun c => (P.letterIter b c).flatMap P.out).length % q =
    ((P.letterIter b a).flatMap P.out).length % q
  rw [h2, ← List.flatMap_assoc]
  have e2 : (P.letterIter e a).flatMap (P.letterIter b) = P.letterIter (b + e) a := by
    show ((substWord P.subst)^[e] [a]).flatMap (fun c => (substWord P.subst)^[b] [c]) =
      (substWord P.subst)^[b + e] [a]
    exact (iterate_substWord_add_single P.subst b e a).symm
  rw [e2]

/-- Paper: d:cylinder-recoding, residue part with the length clause (level change
`j ↦ b + ej`) and the polynomial bounds. -/
theorem residueLengths_holds : ResidueLengthsStatement := by
  intro P h q hq Φ
  obtain ⟨b, e, he, hcong⟩ := exists_congruent_powShift P q hq
  set Q := P.powShift b e he with hQdef
  have hQ : Q.Nonerasing := powShift_nonerasing h b e he
  set lab : ℕ → Q.Letter × Fin q :=
    fun m => (Q.srcFix m, ⟨Q.outLen m % q, Nat.mod_lt _ (by omega)⟩) with hlab
  set σ' : Q.Letter × Fin q → List (Q.Letter × Fin q) := fun z =>
    (List.range (Q.subst z.1).length).map fun r =>
      ((Q.subst z.1).getD r Q.start,
        ⟨((z.2 : ℕ) + (((Q.subst z.1).take r).flatMap Q.out).length) % q,
          Nat.mod_lt _ (by omega)⟩) with hσ'
  set π' : Q.Letter × Fin q → List ℂ := fun z =>
    (List.range (Q.out z.1).length).map fun j =>
      Φ (((z.2 : ℕ) + j) % q) ((Q.out z.1).getD j 0) with hπ'
  set obs : ℕ → ℂ := fun n => Φ (n % q) (Q.word n) with hobs
  have hlab2 : ∀ m, ((lab m).2 : ℕ) = Q.outLen m % q := fun m => rfl
  have hσ : ∀ m, σ' (lab m) = (List.range (Q.subst (Q.srcFix m)).length).map
      fun i => lab (Q.substLen m + i) := by
    intro m
    simp only [hσ']
    refine List.map_congr_left fun r hr => ?_
    have hr' : r < (Q.subst (Q.srcFix m)).length := List.mem_range.mp hr
    refine Prod.ext ?_ ?_
    · show (Q.subst (Q.srcFix m)).getD r Q.start = Q.srcFix (Q.substLen m + r)
      conv_lhs => rw [subst_srcFix_eq hQ m]
      rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map, List.getElem_range]
    · apply Fin.ext
      show ((lab m).2 + (((Q.subst (Q.srcFix m)).take r).flatMap Q.out).length) % q =
        Q.outLen (Q.substLen m + r) % q
      rw [hlab2]
      have htake : (Q.subst (Q.srcFix m)).take r =
          (List.range r).map fun i => Q.srcFix (Q.substLen m + i) := by
        conv_lhs => rw [subst_srcFix_eq hQ m]
        rw [← List.map_take, List.take_range, min_eq_left hr'.le]
      rw [htake, outLen_add]
      have hcongm : Q.outLen (Q.substLen m) % q = Q.outLen m % q := by
        have e1 : Q.outLen (Q.substLen m) =
            (((List.range m).map Q.srcFix).flatMap fun a => (Q.subst a).flatMap Q.out).length := by
          rw [outLen, ← flatMap_subst_srcFix hQ m, List.flatMap_assoc]
        rw [e1, outLen]
        exact length_flatMap_mod _ _ _ q hcong
      rw [Nat.mod_add_mod, Nat.add_mod (Q.outLen (Q.substLen m)), hcongm, ← Nat.add_mod]
  have hπ : ∀ m, π' (lab m) = (List.range (Q.out (Q.srcFix m)).length).map
      fun j => obs (Q.outLen m + j) := by
    intro m
    simp only [hπ']
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < (Q.out (Q.srcFix m)).length := List.mem_range.mp hj
    show Φ (((lab m).2 + j) % q) ((Q.out (Q.srcFix m)).getD j 0) =
      Φ ((Q.outLen m + j) % q) (Q.word (Q.outLen m + j))
    rw [hlab2, Nat.mod_add_mod]
    congr 1
    conv_lhs => rw [out_srcFix_eq hQ m]
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_range]
  have hfst : ∀ z : Q.Letter × Fin q, (σ' z).map Prod.fst = Q.subst z.1 := by
    intro z
    simp only [hσ', List.map_map]
    exact map_getD_range (Q.subst z.1) Q.start
  have hlenπ : ∀ z : Q.Letter × Fin q, (π' z).length = (Q.out z.1).length := by
    intro z; simp [hπ']
  set P' := labPres hQ lab σ' π' obs hσ hπ with hP'
  have hlen : ∀ (j : ℕ) (z : P'.Letter), completeLength P' j z = completeLength P (b + e * j) z.1 :=
    fun j z => (completeLength_of_fst (P' := P') (P := Q) Prod.fst hfst hlenπ j z).trans
      (completeLength_powShift P b e he j z.1)
  refine ⟨b, e, he, P', ⟨fun z => ?_, fun z => ?_⟩, fun n => ?_,
    ⟨id, Function.injective_id, ?_, hlen⟩, ?_⟩
  · show σ' z ≠ []
    refine List.ne_nil_of_length_pos ?_
    simpa [hσ'] using List.length_pos_of_ne_nil (hQ.1 z.1)
  · show π' z ≠ []
    refine List.ne_nil_of_length_pos ?_
    rw [hlenπ z]
    exact List.length_pos_of_ne_nil (hQ.2 z.1)
  · rw [labPres_word hQ lab σ' π' obs hσ hπ n, hobs]
    show Φ (n % q) (Q.word n) = Φ (n % q) (P.word n)
    rw [hQdef, powShift_word]
  · show Q.srcFix 0 = P.start
    rw [srcFix_zero]
    rfl
  · rintro d ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have := hC 0 P.start
      simp only [CharP.cast_eq_zero, zero_add, one_pow, mul_one] at this
      exact le_trans (Nat.cast_nonneg _) this
    refine ⟨C * ((b : ℝ) + e + 1) ^ d, fun j z => ?_⟩
    rw [hlen j z]
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc (completeLength P (b + e * j) z.1 : ℝ) ≤ C * (((b + e * j : ℕ) : ℝ) + 1) ^ d := hC _ _
      _ ≤ C * (((b : ℝ) + e + 1) * ((j : ℝ) + 1)) ^ d := by
          gcongr
          push_cast
          nlinarith [mul_nonneg hb hj]
      _ = C * ((b : ℝ) + e + 1) ^ d * ((j : ℝ) + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- Paper: d:cylinder-recoding, both parts with lengths and polynomial bounds. -/
theorem cylinderRecodingFull_holds : CylinderRecodingFullStatement :=
  ⟨cylinderLengths_holds, residueLengths_holds⟩

end

end GelfondSarnak.MorphicSystems
