import GelfondSarnak.Morphic.LogPhaseSplit
import GelfondSarnak.Morphic.Erasure

/-!
# Lemma `d:cylinder-recoding`: cylinder observations and position residues

Paper, Lemma d:cylinder-recoding ("Cylinders and position residues"): "Let the
observation be a width-`w` table `f`. On legal source tuples `v = a_0 ⋯ a_{w−1}` define
`σ̂(v) = (σ(v)_{[r,r+w)})_{0≤r<|σ(a_0)|}`, `π̂(v) = (f(π(v)_{[r,r+w)}))_{0≤r<|π(a_0)|}`. [...]
Since `M^j u` is eventually periodic modulo `q`, replace the output by `πσ^b` and the substitution
by a period power so that `Mu ≡ u (mod q)`. For `σ(a) = a_1 ⋯ a_k` define
`σ̃(a, r) = (a_i, r + ∑_{h<i} u_{a_h})`. In `π̃(a, r)` decorate output slot `j` by `r + j`."

Both decorations are done at once: the new letters are source tuples of width `L + 1` together
with the residue of the starting output position. The general principle
(`exists_presentation_of_labelling`): a labelling of the source fixed point that is compatible
with the substitution and the output morphism presents the observed word.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter

/-! ### Lists over ranges -/

/-- Concatenating consecutive blocks of a sequence. -/
theorem flatMap_range_eq_map_range {β : Type*} (F : ℕ → List β) (g : ℕ → β) (c S : ℕ → ℕ)
    (hS0 : S 0 = 0) (hS : ∀ m, S (m + 1) = S m + c m)
    (hF : ∀ m, F m = (List.range (c m)).map fun i => g (S m + i)) (n : ℕ) :
    (List.range n).flatMap F = (List.range (S n)).map g := by
  induction n with
  | zero => simp [hS0]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, hS, List.range_add, List.map_append,
      List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hF n]
    rfl

/-- Splitting a block decomposition at `m`. -/
theorem flatMap_range_shift {β : Type*} (G : ℕ → List β) (g : ℕ → β) (Len : ℕ → ℕ)
    (h : ∀ n, (List.range n).flatMap G = (List.range (Len n)).map g) (m w : ℕ) :
    ((List.range w).map (m + ·)).flatMap G =
      (List.range (Len (m + w) - Len m)).map fun i => g (Len m + i) := by
  have h1 := h (m + w)
  rw [List.range_add, List.flatMap_append, h m, List.flatMap_map] at h1
  have hle : Len m ≤ Len (m + w) := by
    have := congrArg List.length h1
    simp only [List.length_append, List.length_map, List.length_range] at this
    omega
  have h2 : (List.range (Len (m + w))).map g = (List.range (Len m)).map g ++
      (List.range (Len (m + w) - Len m)).map fun i => g (Len m + i) := by
    conv_lhs => rw [show Len (m + w) = Len m + (Len (m + w) - Len m) by omega]
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  rw [h2] at h1
  rw [List.flatMap_map]
  exact List.append_cancel_left h1

theorem length_flatMap_range_shift_ge {β : Type*} (G : ℕ → List β) (hG : ∀ l, 1 ≤ (G l).length)
    (m w : ℕ) (hw : 1 ≤ w) :
    (G m).length + (w - 1) ≤ (((List.range w).map (m + ·)).flatMap G).length := by
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw'
    · simp
    · rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
      have := ih hw'
      have h2 : 1 ≤ ((([w].map (m + ·))).flatMap G).length := by simpa using hG (m + w)
      omega

/-! ### The source fixed point of a nonerasing presentation -/

namespace MorphicPresentation

variable (P : MorphicPresentation)

theorem iterate_substWord_nil (k : ℕ) : (substWord P.subst)^[k] [] = [] := by
  rw [iterate_substWord_eq_flatMap]; rfl

theorem tail_ne_nil : P.tail ≠ [] := by
  intro ht
  have hiter : ∀ k, P.iter k = [P.start] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [P.iter_succ, ih, ht, P.iterate_substWord_nil, List.append_nil]
  obtain ⟨k, hk⟩ := (P.unbounded.eventually (eventually_gt_atTop (P.out P.start).length)).exists
  have : (P.outWord k).length = (P.out P.start).length := by
    rw [outWord, hiter k]; simp
  have hk' : (P.out P.start).length < (P.outWord k).length := hk
  rw [this] at hk'
  exact lt_irrefl _ hk'

variable {P}

theorem lt_length_iter (h : P.Nonerasing) (k : ℕ) : k < (P.iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [P.iter_succ, List.length_append]
    have : (substWord P.subst)^[k] P.tail ≠ [] :=
      P.iterate_substWord_ne_nil h.1 k P.tail_ne_nil
    have h2 := List.length_pos_of_ne_nil this
    omega

variable (P)

/-- The source fixed point `σ^∞(a_*)`. -/
def srcFix (m : ℕ) : P.Letter := (P.iter m).getD m P.start

variable {P}

theorem srcFix_eq (h : P.Nonerasing) {m k : ℕ} (hm : m < (P.iter k).length) :
    P.srcFix m = (P.iter k).getD m P.start := by
  unfold srcFix
  have hm' : m < (P.iter m).length := P.lt_length_iter h m
  rcases le_total m k with hle | hle
  · obtain ⟨t, ht⟩ := P.iter_prefix hle
    rw [← ht, List.getD_append _ _ _ _ hm']
  · obtain ⟨t, ht⟩ := P.iter_prefix hle
    rw [← ht, List.getD_append _ _ _ _ hm]

theorem iter_eq_map (h : P.Nonerasing) (k : ℕ) :
    P.iter k = (List.range (P.iter k).length).map P.srcFix := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, srcFix_eq h h1, List.getD_eq_getElem _ _ h1]

theorem map_srcFix_eq_take (h : P.Nonerasing) {n k : ℕ} (hn : n ≤ (P.iter k).length) :
    (List.range n).map P.srcFix = (P.iter k).take n := by
  rw [iter_eq_map h k, ← List.map_take, List.take_range, min_eq_left hn]

variable (P)

/-- `|σ(x_{[0,n)})|`. -/
def substLen (n : ℕ) : ℕ := (((List.range n).map P.srcFix).flatMap P.subst).length

/-- `|π(x_{[0,n)})|`. -/
def outLen (n : ℕ) : ℕ := (((List.range n).map P.srcFix).flatMap P.out).length

variable {P}

theorem substLen_succ (m : ℕ) : P.substLen (m + 1) = P.substLen m + (P.subst (P.srcFix m)).length := by
  simp [substLen, List.range_succ, List.flatMap_append]

theorem outLen_succ (m : ℕ) : P.outLen (m + 1) = P.outLen m + (P.out (P.srcFix m)).length := by
  simp [outLen, List.range_succ, List.flatMap_append]

/-- The fixed point property `σ(x) = x`. -/
theorem flatMap_subst_srcFix (h : P.Nonerasing) (n : ℕ) :
    ((List.range n).map P.srcFix).flatMap P.subst = (List.range (P.substLen n)).map P.srcFix := by
  have hn : n ≤ (P.iter n).length := (P.lt_length_iter h n).le
  have hpre : ((List.range n).map P.srcFix).flatMap P.subst <+: P.iter (n + 1) := by
    rw [map_srcFix_eq_take h hn]
    have e : P.iter (n + 1) = (P.iter n).flatMap P.subst := by
      show (substWord P.subst)^[n + 1] [P.start] = _
      rw [Function.iterate_succ_apply']
      rfl
    rw [e]
    conv_rhs => rw [← List.take_append_drop n (P.iter n)]
    rw [List.flatMap_append]
    exact List.prefix_append _ _
  have hlen : P.substLen n ≤ (P.iter (n + 1)).length := hpre.length_le
  rw [List.prefix_iff_eq_take.mp hpre, iter_eq_map h (n + 1), ← List.map_take, List.take_range]
  rw [show (((List.range n).map P.srcFix).flatMap P.subst).length = P.substLen n from rfl,
    min_eq_left hlen]

/-- The output of the source fixed point is the word. -/
theorem flatMap_out_srcFix (h : P.Nonerasing) (n : ℕ) :
    ((List.range n).map P.srcFix).flatMap P.out = (List.range (P.outLen n)).map P.word := by
  have hn : n ≤ (P.iter n).length := (P.lt_length_iter h n).le
  have hpre : ((List.range n).map P.srcFix).flatMap P.out <+: P.outWord n := by
    rw [map_srcFix_eq_take h hn, outWord]
    conv_rhs => rw [← List.take_append_drop n (P.iter n)]
    rw [List.flatMap_append]
    exact List.prefix_append _ _
  refine List.ext_getElem (by simp [outLen]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  have hi : i < (P.outWord n).length := lt_of_lt_of_le h1 hpre.length_le
  rw [P.word_eq_getD hi, List.getD_eq_getElem _ _ hi]
  exact hpre.getElem h1

/-! ### Labellings of the source fixed point -/

/-- Paper, proof of d:cylinder-recoding ("Partitioning starting positions by their first-level
parent proves inductively that `π̂σ̂^j(v)` is the observed word"): a labelling of the source fixed
point compatible with the substitution and the output morphism presents the observed word. -/
theorem exists_presentation_of_labelling {P : MorphicPresentation} (h : P.Nonerasing)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (lab : ℕ → Λ) (σ' : Λ → List Λ) (π' : Λ → List ℂ)
    (obs : ℕ → ℂ)
    (hσ : ∀ m, σ' (lab m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => lab (P.substLen m + i))
    (hπ : ∀ m, π' (lab m) = (List.range (P.out (P.srcFix m)).length).map
      fun j => obs (P.outLen m + j)) :
    ∃ P' : MorphicPresentation, ∀ n, P'.word n = obs n := by
  have hS := fun n => flatMap_range_eq_map_range (fun m => σ' (lab m)) lab
      (fun m => (P.subst (P.srcFix m)).length) P.substLen (by simp [substLen]) substLen_succ hσ n
  have hT := fun n => flatMap_range_eq_map_range (fun m => π' (lab m)) obs
      (fun m => (P.out (P.srcFix m)).length) P.outLen (by simp [outLen]) outLen_succ hπ n
  have hlen : ∀ k, P.substLen (P.iter k).length = (P.iter (k + 1)).length := by
    intro k
    have e : P.iter (k + 1) = (P.iter k).flatMap P.subst := by
      show (substWord P.subst)^[k + 1] [P.start] = _
      rw [Function.iterate_succ_apply']
      rfl
    rw [e, substLen]
    conv_rhs => rw [iter_eq_map h k]
  have hlenT : ∀ k, P.outLen (P.iter k).length = (P.outWord k).length := by
    intro k
    rw [outLen, outWord]
    conv_rhs => rw [iter_eq_map h k]
  have hit : ∀ k, (substWord σ')^[k] [lab 0] = (List.range (P.iter k).length).map lab := by
    intro k
    induction k with
    | zero => simp [iter]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, substWord, List.flatMap_map, hS, hlen]
  have hout : ∀ k, ((substWord σ')^[k] [lab 0]).flatMap π' =
      (List.range (P.outWord k).length).map obs := by
    intro k
    rw [hit, List.flatMap_map, hT, hlenT]
  have hpos : 1 ≤ (P.subst (P.srcFix 0)).length := List.length_pos_of_ne_nil (h.1 _)
  have hstart : σ' (lab 0) = lab 0 :: ((List.range ((P.subst (P.srcFix 0)).length - 1)).map
      fun i => lab (P.substLen 0 + (i + 1))) := by
    rw [hσ 0]
    conv_lhs => rw [show (P.subst (P.srcFix 0)).length =
      ((P.subst (P.srcFix 0)).length - 1) + 1 by omega]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 : P.substLen 0 = 0 := by simp [substLen]
    rw [h0]
    rfl
  refine ⟨@MorphicPresentation.mk Λ _ _ σ' π' (lab 0) _ hstart ?_, fun n => ?_⟩
  · refine P.unbounded.congr fun k => ?_
    show (P.outWord k).length = (((substWord σ')^[k] [lab 0]).flatMap π').length
    rw [hout]
    simp
  · obtain ⟨k, hk⟩ := MorphicPresentation.exists_outWord_length_gt _ n
    rw [MorphicPresentation.word_eq_getD _ hk]
    have hk' : n < (((substWord σ')^[k] [lab 0]).flatMap π').length := hk
    show (((substWord σ')^[k] [lab 0]).flatMap π').getD n 0 = obs n
    rw [List.getD_eq_getElem _ _ hk']
    simp only [hout, List.getElem_map, List.getElem_range]

/-! ### A power with shifted output -/

theorem powShift_aux (P : MorphicPresentation) (b e j : ℕ) :
    ((substWord fun a => P.letterIter e a)^[j] [P.start]).flatMap
        (fun a => (P.letterIter b a).flatMap P.out) = P.outWord (b + e * j) := by
  rw [P.iterate_substWord_pow, ← List.flatMap_assoc]
  show (((substWord P.subst)^[e * j] [P.start]).flatMap
    fun c => (substWord P.subst)^[b] [c]).flatMap P.out = _
  rw [← iterate_substWord_add_single]
  rfl

/-- The presentation `(σ^e, πσ^b, a_*)`, `e ≥ 1`. -/
def powShift (P : MorphicPresentation) (b e : ℕ) (he : 1 ≤ e) : MorphicPresentation where
  Letter := P.Letter
  subst := fun a => P.letterIter e a
  out := fun a => (P.letterIter b a).flatMap P.out
  start := P.start
  tail := Classical.choose (P.letterIter_start_eq e)
  subst_start := Classical.choose_spec (P.letterIter_start_eq e)
  unbounded := by
    have htend : Tendsto (fun j : ℕ => b + e * j) atTop atTop :=
      tendsto_atTop_mono (fun j => show j ≤ b + e * j by nlinarith) tendsto_id
    refine (P.unbounded.comp htend).congr fun j => ?_
    simp only [Function.comp_apply]
    rw [powShift_aux]
    rfl

theorem powShift_word (P : MorphicPresentation) (b e : ℕ) (he : 1 ≤ e) :
    (P.powShift b e he).word = P.word :=
  P.word_eq_of_outWord _ _ fun j => powShift_aux P b e j

theorem powShift_nonerasing {P : MorphicPresentation} (h : P.Nonerasing) (b e : ℕ) (he : 1 ≤ e) :
    (P.powShift b e he).Nonerasing := by
  refine ⟨fun a => P.iterate_substWord_ne_nil h.1 e (List.cons_ne_nil a []), fun a => ?_⟩
  show (P.letterIter b a).flatMap P.out ≠ []
  intro h0
  rw [List.flatMap_eq_nil_iff] at h0
  have hne : P.letterIter b a ≠ [] := P.iterate_substWord_ne_nil h.1 b (List.cons_ne_nil a [])
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  exact h.2 c (h0 c hc)

theorem sum_map_mod {α : Type*} (l : List α) (f : α → ℕ) (q : ℕ) :
    (l.map f).sum % q = (l.map fun a => f a % q).sum % q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, ih, ← Nat.add_mod,
      Nat.add_mod (f a % q), Nat.mod_mod, ← Nat.add_mod]

/-- Paper, proof of d:cylinder-recoding: "Since `M^ju` is eventually periodic modulo `q`,
replace the output by `πσ^b` and the substitution by a period power so that `Mu ≡ u (mod q)`." -/
theorem exists_congruent_presentation (P : MorphicPresentation) (h : P.Nonerasing) (q : ℕ)
    (hq : 1 ≤ q) : ∃ Q : MorphicPresentation, Q.Nonerasing ∧ Q.word = P.word ∧
      ∀ a, ((Q.subst a).flatMap Q.out).length % q = (Q.out a).length % q := by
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
      have e : P.letterIter (k + 1) a = (P.subst a).flatMap (P.letterIter k) := by
        show (substWord P.subst)^[k + 1] [a] = _
        rw [iterate_substWord_add_single]
        simp only [Function.iterate_one, substWord, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rfl
      rw [e, List.flatMap_assoc, List.length_flatMap, ← sum_map_mod]
  obtain ⟨b, e, he, hper⟩ := exists_iterate_periodic Ψ x0
  refine ⟨P.powShift b e he, powShift_nonerasing h b e he, powShift_word P b e he,
    fun (a : P.Letter) => ?_⟩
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


/-! ### Windows of the source fixed point -/

variable {P : MorphicPresentation}

theorem subst_window (h : P.Nonerasing) (m w : ℕ) :
    ((List.range w).map (m + ·)).flatMap (fun l => P.subst (P.srcFix l)) =
      (List.range (P.substLen (m + w) - P.substLen m)).map fun i => P.srcFix (P.substLen m + i) :=
  flatMap_range_shift _ _ _ (fun n => by
    have := flatMap_subst_srcFix h n; rwa [List.flatMap_map] at this) m w

theorem out_window (h : P.Nonerasing) (m w : ℕ) :
    ((List.range w).map (m + ·)).flatMap (fun l => P.out (P.srcFix l)) =
      (List.range (P.outLen (m + w) - P.outLen m)).map fun i => P.word (P.outLen m + i) :=
  flatMap_range_shift _ _ _ (fun n => by
    have := flatMap_out_srcFix h n; rwa [List.flatMap_map] at this) m w

theorem subst_srcFix_eq (h : P.Nonerasing) (m : ℕ) :
    P.subst (P.srcFix m) = (List.range (P.subst (P.srcFix m)).length).map
      fun i => P.srcFix (P.substLen m + i) := by
  have := subst_window h m 1
  simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.add_zero] at this
  rw [this, substLen_succ, Nat.add_sub_cancel_left]
  simp

theorem outLen_add (a r : ℕ) : P.outLen (a + r) =
    P.outLen a + (((List.range r).map fun i => P.srcFix (a + i)).flatMap P.out).length := by
  simp only [outLen, List.range_add, List.map_append, List.map_map, List.flatMap_append,
    List.length_append]
  rfl

theorem length_flatMap_mod {α β : Type*} (l : List α) (F G : α → List β) (q : ℕ)
    (hFG : ∀ a, (F a).length % q = (G a).length % q) :
    (l.flatMap F).length % q = (l.flatMap G).length % q := by
  rw [List.length_flatMap, List.length_flatMap, sum_map_mod, sum_map_mod (f := fun a => (G a).length)]
  congr 2
  exact List.map_congr_left fun a _ => hFG a

end MorphicPresentation

open MorphicPresentation in
/-- Paper: Lemma d:cylinder-recoding in the combined form `CylinderRecoding`: after a
nonerasing presentation (`exists_nonerasing`) and the power with shifted output making
`|πσ(a)| ≡ |π(a)| (mod q)` (`exists_congruent_presentation`), the letters `(v, ρ)` with a source
tuple `v` of width `L + 1` and the residue `ρ` of the starting output position, the substitution
`σ̂(v, ρ) = (σ(v)_{[r, r+L+1)}, ρ + |π(σ(v_0)_{[0,r)})|)_{r<|σ(v_0)|}` and the output
`π̂(v, ρ) = (Φ(ρ + j, π(v)_{[j, j+L)}))_{j<|π(v_0)|}` present the observed word
(`exists_presentation_of_labelling`). This proves `CylinderRecoding`. -/
theorem cylinderRecoding_holds : CylinderRecoding := by
  intro P L q hq Φ hΦ
  classical
  obtain ⟨P0, h0, hw0⟩ := P.exists_nonerasing
  obtain ⟨Q, hQ, hwQ, hcong⟩ := P0.exists_congruent_presentation h0 q hq
  have hΦk : ∀ r k u, Φ (r + q * k) u = Φ r u := by
    intro r k u
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hΦ, ih]
  set w : ℕ := L + 1 with hw
  set ext : (Fin w → Q.Letter) → ℕ → Q.Letter :=
    fun v i => if hi : i < w then v ⟨i, hi⟩ else Q.start with hext
  set lab : ℕ → (Fin w → Q.Letter) × Fin q := fun m =>
    (fun i => Q.srcFix (m + i), ⟨Q.outLen m % q, Nat.mod_lt _ (by omega)⟩) with hlab
  set σ' : (Fin w → Q.Letter) × Fin q → List ((Fin w → Q.Letter) × Fin q) := fun z =>
    (List.range (Q.subst (z.1 0)).length).map fun r =>
      (fun i : Fin w => (((List.range w).map (ext z.1)).flatMap Q.subst).getD (r + i) Q.start,
        ⟨((z.2 : ℕ) + (((Q.subst (z.1 0)).take r).flatMap Q.out).length) % q,
          Nat.mod_lt _ (by omega)⟩) with hσ'
  set π' : (Fin w → Q.Letter) × Fin q → List ℂ := fun z =>
    (List.range (Q.out (z.1 0)).length).map fun j =>
      Φ ((z.2 : ℕ) + j)
        (fun i : Fin L => (((List.range w).map (ext z.1)).flatMap Q.out).getD (j + i) 0) with hπ'
  set obs : ℕ → ℂ := fun n => Φ n (fun i => Q.word (n + i)) with hobs
  have hext_lab : ∀ m, (List.range w).map (ext (lab m).1) =
      ((List.range w).map (m + ·)).map Q.srcFix := by
    intro m
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < w := List.mem_range.mp hi
    simp only [hext, hlab, hi', ↓reduceDIte, Function.comp_apply]
  have hlab1 : ∀ m (i : Fin w), (lab m).1 i = Q.srcFix (m + i) := fun m i => rfl
  have hlab2 : ∀ m, ((lab m).2 : ℕ) = Q.outLen m % q := fun m => rfl
  have hGpos : ∀ l, 1 ≤ (Q.subst (Q.srcFix l)).length :=
    fun l => List.length_pos_of_ne_nil (hQ.1 _)
  have hHpos : ∀ l, 1 ≤ (Q.out (Q.srcFix l)).length :=
    fun l => List.length_pos_of_ne_nil (hQ.2 _)
  -- the substitution
  have hσ : ∀ m, σ' (lab m) = (List.range (Q.subst (Q.srcFix m)).length).map
      fun i => lab (Q.substLen m + i) := by
    intro m
    have h0 : (lab m).1 0 = Q.srcFix m := by rw [hlab1]; simp
    simp only [hσ', h0]
    refine List.map_congr_left fun r hr => ?_
    have hr' : r < (Q.subst (Q.srcFix m)).length := List.mem_range.mp hr
    refine Prod.ext ?_ ?_
    · funext i
      have hL := length_flatMap_range_shift_ge (fun l => Q.subst (Q.srcFix l)) hGpos m w
        (by omega)
      rw [subst_window hQ m w, List.length_map, List.length_range] at hL
      have hlt : r + i < Q.substLen (m + w) - Q.substLen m := by
        have := i.2; omega
      show (((List.range w).map (ext (lab m).1)).flatMap Q.subst).getD (r + i) Q.start =
        Q.srcFix (Q.substLen m + r + i)
      rw [hext_lab m, List.flatMap_map, subst_window hQ m w,
        List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range,
        add_assoc]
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
  -- the output
  have hπ : ∀ m, π' (lab m) = (List.range (Q.out (Q.srcFix m)).length).map
      fun j => obs (Q.outLen m + j) := by
    intro m
    have h0 : (lab m).1 0 = Q.srcFix m := by rw [hlab1]; simp
    simp only [hπ', h0]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < (Q.out (Q.srcFix m)).length := List.mem_range.mp hj
    have hL := length_flatMap_range_shift_ge (fun l => Q.out (Q.srcFix l)) hHpos m w (by omega)
    rw [out_window hQ m w, List.length_map, List.length_range] at hL
    have hper : Φ ((lab m).2 + j) = Φ (Q.outLen m + j) := by
      funext u
      rw [hlab2]
      have e : Q.outLen m + j = (Q.outLen m % q + j) + q * (Q.outLen m / q) := by
        have := Nat.mod_add_div (Q.outLen m) q; omega
      rw [e, hΦk]
    rw [hper, hobs]
    congr 1
    funext i
    have hlt : j + i < Q.outLen (m + w) - Q.outLen m := by have := i.2; omega
    rw [hext_lab m, List.flatMap_map, out_window hQ m w,
      List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range,
      add_assoc]
  obtain ⟨P', hP'⟩ := exists_presentation_of_labelling hQ lab σ' π' obs hσ hπ
  refine ⟨P', fun n => ?_⟩
  rw [hP', hobs, hwQ, hw0]

end
end GelfondSarnak.Morphic
