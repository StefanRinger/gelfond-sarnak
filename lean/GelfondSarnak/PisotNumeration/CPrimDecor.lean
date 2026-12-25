import GelfondSarnak.PisotNumeration.CPrimUniform

/-!
# The residue-labelled primitive output system (proof of `c:primitive-means`)

Paper, proof of `c:primitive-means`: "Fix `D₁`. … Choose `m₀, p` so this vector is constant
… For each occurrence `τ^p(a) = u b u'`, the residue `ℓ(u) = |π τ^{m_j}(u)| mod D₁` is
independent of `j` … On pairs `(a, r)` draw the edge `(a, r) → (b, r + ℓ(u))`. A letter path
back after this edge makes a loop with some residue increment; repeating that loop at most
`D₁` times returns to its source residue. Every edge consequently stays in one strongly
connected component. Each component contains `(a₀, r)` for some `r`, with a one-step loop from
the initial `a₀` in `τ^p(a₀)`."

We work with normalized data `CPrimSys` (the substitution `σ = τ^p` after the power
normalization, the output `ρ = π τ^{m₀}`, modulus `M = D₁`): every letter occurs in every
`σ(a)`, `|σ(a)| ≥ 2`, `σ(a₀)` begins with `a₀`, `ρ` is nonerasing and
`|ρ σ(a)| ≡ |ρ(a)| (mod M)`. The residue-labelled substitution on pairs `(a, r)` is
`σ̃(a, r) = (b₁, r)(b₂, r + |ρ(b₁)|) ⋯` for `σ(a) = b₁ b₂ ⋯`, with output
`ρ̃(a, r) = (ρ(a)₀, r)(ρ(a)₁, r + 1) ⋯`. Restricted to the component of `(a₀, 0)` it is a
primitive nonerasing presentation (`pres`, `pres_primitive`); its word is the reference
output `X_∞ = ρ(σ^∞(a₀))` with each letter labelled by its position modulo `M`
(`pres_word`). The uniform window band of `CPrimUniform` then gives uniform progression
frequencies of `X_j` (`band`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic GelfondSarnak.Morphic.MorphicPresentation

noncomputable section

/-! ### Residue decorations of words -/

/-- Source letters labelled with the residue of the start of their output block. -/
def cprimDS {A B : Type*} {M : ℕ} (ρ : A → List B) : List A → ZMod M → List (A × ZMod M)
  | [], _ => []
  | a :: l, r => (a, r) :: cprimDS ρ l (r + ((ρ a).length : ZMod M))

/-- Output letters labelled with the residue of their position. -/
def cprimDO {B : Type*} {M : ℕ} : List B → ZMod M → List (B × ZMod M)
  | [], _ => []
  | b :: l, r => (b, r) :: cprimDO l (r + 1)

section Decorations

variable {A B : Type*} {M : ℕ} (ρ : A → List B)

theorem cprimDS_append (l l' : List A) (r : ZMod M) :
    cprimDS ρ (l ++ l') r = cprimDS ρ l r ++ cprimDS ρ l' (r + ((l.flatMap ρ).length : ZMod M)) := by
  induction l generalizing r with
  | nil => simp [cprimDS]
  | cons a l ih =>
    simp only [List.cons_append, cprimDS, ih, List.flatMap_cons, List.length_append,
      Nat.cast_add, add_assoc]

theorem cprimDO_append (l l' : List B) (r : ZMod M) :
    cprimDO (l ++ l') r = cprimDO l r ++ cprimDO l' (r + (l.length : ZMod M)) := by
  induction l generalizing r with
  | nil => simp [cprimDO]
  | cons a l ih =>
    simp only [List.cons_append, cprimDO, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 2
    ring

@[simp] theorem cprimDO_length (l : List B) (r : ZMod M) : (cprimDO l r).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [cprimDO, ih]

@[simp] theorem cprimDS_length (l : List A) (r : ZMod M) : (cprimDS ρ l r).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [cprimDS, ih]

theorem cprimDO_getElem (l : List B) (r : ZMod M) (i : ℕ) (hi : i < (cprimDO l r).length) :
    (cprimDO l r)[i] = (l[i]'(by simpa using hi), r + (i : ZMod M)) := by
  induction l generalizing r i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [cprimDO]
    | succ i =>
      simp only [cprimDO, List.getElem_cons_succ]
      rw [ih]
      simp only [Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
      ring

theorem cprimDS_shift (l : List A) (r q : ZMod M) :
    cprimDS ρ l (r + q) = (cprimDS ρ l r).map fun x => (x.1, x.2 + q) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [cprimDS, List.map_cons]
    rw [show r + q + ((ρ a).length : ZMod M) = r + ((ρ a).length : ZMod M) + q by ring, ih]

theorem cprimDS_map_fst (l : List A) (r : ZMod M) : (cprimDS ρ l r).map Prod.fst = l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [cprimDS, ih]

theorem cprimDS_flatMap (l : List A) (r : ZMod M) :
    (cprimDS ρ l r).flatMap (fun x => cprimDO (ρ x.1) x.2) = cprimDO (l.flatMap ρ) r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [cprimDS, List.flatMap_cons, ih, cprimDO_append]

end Decorations

/-! ### Normalized data -/

/-- Normalized data for the proof of Paper: c:primitive-means: a substitution `σ` with every
letter in every image and images of length at least two, prolongable at `a₀`, and a
nonerasing output `ρ` whose image lengths are stable modulo `M` under `σ`. -/
structure CPrimSys (A : Type) [Fintype A] [DecidableEq A] (B : Type*) (M : ℕ) where
  σ : A → List A
  ρ : A → List B
  a0 : A
  t : List A
  hall : ∀ a b, b ∈ σ a
  hlen : ∀ a, 2 ≤ (σ a).length
  hstart : σ a0 = a0 :: t
  hres : ∀ a, ((((σ a).flatMap ρ).length : ℕ) : ZMod M) = (((ρ a).length : ℕ) : ZMod M)
  hne : ∀ a, ρ a ≠ []

namespace CPrimSys

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type*} {M : ℕ} (S : CPrimSys A B M)

/-- The reference output prefix `X_j = ρ(σ^j(a₀))`. -/
def X (j : ℕ) : List B := ((substWord S.σ)^[j] [S.a0]).flatMap S.ρ

/-- The residue-labelled substitution. -/
def sigT (x : A × ZMod M) : List (A × ZMod M) := cprimDS S.ρ (S.σ x.1) x.2

theorem substWord_sigT (l : List A) (r : ZMod M) :
    substWord S.sigT (cprimDS S.ρ l r) = cprimDS S.ρ (substWord S.σ l) r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [cprimDS, substWord_cons, ih, sigT]
    rw [cprimDS_append, S.hres a]

theorem iterate_substWord_sigT (j : ℕ) (l : List A) (r : ZMod M) :
    (substWord S.sigT)^[j] (cprimDS S.ρ l r) = cprimDS S.ρ ((substWord S.σ)^[j] l) r := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, S.substWord_sigT, ih]

/-! ### The residue graph -/

/-- An edge of the residue graph. -/
def Step (x y : A × ZMod M) : Prop := y ∈ S.sigT x

/-- The root state `(a₀, 0)`. -/
def s0 : A × ZMod M := (S.a0, 0)

theorem step_shift {a b : A} {r y : ZMod M} (h : S.Step (a, r) (b, y)) (q : ZMod M) :
    S.Step (a, r + q) (b, y + q) := by
  unfold Step sigT at *
  rw [cprimDS_shift, List.mem_map]
  exact ⟨(b, y), h, rfl⟩

theorem exists_step (a b : A) (r : ZMod M) : ∃ z, S.Step (a, r) (b, z) := by
  have hb : b ∈ (cprimDS S.ρ (S.σ a) r).map Prod.fst := by
    rw [cprimDS_map_fst]; exact S.hall a b
  obtain ⟨⟨b', z⟩, hz, rfl⟩ := List.mem_map.mp hb
  exact ⟨z, hz⟩

theorem loop_mul {a : A} {δ : ZMod M} (h : ∀ q : ZMod M, Relation.ReflTransGen S.Step (a, q) (a, q + δ))
    (q : ZMod M) (m : ℕ) : Relation.ReflTransGen S.Step (a, q) (a, q + (m : ZMod M) * δ) := by
  induction m with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ m ih =>
    refine ih.trans ?_
    have := h (q + (m : ZMod M) * δ)
    rw [show q + ((m + 1 : ℕ) : ZMod M) * δ = q + (m : ZMod M) * δ + δ by push_cast; ring]
    exact this

/-- Paper, proof of c:primitive-means: every edge of the residue graph can be reversed by a
path ("repeating that loop at most `D₁` times returns to its source residue"). -/
theorem step_reverse [NeZero M] {x y : A × ZMod M} (h : S.Step x y) :
    Relation.ReflTransGen S.Step y x := by
  obtain ⟨a, r⟩ := x
  obtain ⟨b, y⟩ := y
  obtain ⟨z, hz⟩ := S.exists_step b a y
  set δ := z - r with hδ
  have hloop : ∀ q : ZMod M, Relation.ReflTransGen S.Step (a, q) (a, q + δ) := by
    intro q
    have h1 := S.step_shift h (q - r)
    have h2 := S.step_shift hz (q - r)
    rw [show r + (q - r) = q by ring] at h1
    rw [show z + (q - r) = q + δ by rw [hδ]; ring] at h2
    exact (Relation.ReflTransGen.single h1).tail h2
  have h3 := S.loop_mul hloop z (M - 1)
  have hM : ((M - 1 : ℕ) : ZMod M) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)), ZMod.natCast_self]; simp
  rw [hM, show z + -1 * δ = r by rw [hδ]; ring] at h3
  exact (Relation.ReflTransGen.single hz).trans h3

theorem rtg_symm [NeZero M] {x y : A × ZMod M} (h : Relation.ReflTransGen S.Step x y) :
    Relation.ReflTransGen S.Step y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (S.step_reverse hbc).trans ih

theorem mem_iter_trans {x y z : A × ZMod M} {m n : ℕ} (h1 : y ∈ (substWord S.sigT)^[m] [x])
    (h2 : z ∈ (substWord S.sigT)^[n] [y]) : z ∈ (substWord S.sigT)^[n + m] [x] := by
  rw [iterate_substWord_add_single, List.mem_flatMap]
  exact ⟨y, h1, h2⟩

theorem step_iff {x y : A × ZMod M} : S.Step x y ↔ y ∈ (substWord S.sigT)^[1] [x] := by
  simp [Step, substWord]

theorem rtg_iff {x y : A × ZMod M} :
    Relation.ReflTransGen S.Step x y ↔ ∃ n, y ∈ (substWord S.sigT)^[n] [x] := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨1 + n, S.mem_iter_trans hn (S.step_iff.mp hbc)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hn
      rw [hn]
    | succ n ih =>
      rw [show n + 1 = 1 + n by ring, iterate_substWord_add_single, List.mem_flatMap] at hn
      obtain ⟨c, hc, hyc⟩ := hn
      exact (ih hc).tail (S.step_iff.mpr hyc)

theorem s0_mem_sigT : S.s0 ∈ S.sigT S.s0 := by
  simp [sigT, s0, S.hstart, cprimDS]

theorem s0_mem_iter (n : ℕ) : S.s0 ∈ (substWord S.sigT)^[n] [S.s0] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := S.mem_iter_trans (n := 1) ih (S.step_iff.mp S.s0_mem_sigT)
    rwa [Nat.add_comm] at this

/-! ### The presentation on the root component -/

/-- The states of the strongly connected component of the root. -/
abbrev Letter : Type := {x : A × ZMod M // Relation.ReflTransGen S.Step S.s0 x}

instance [NeZero M] : Fintype S.Letter := Fintype.ofFinite _

/-- The residue-labelled substitution restricted to the root component. -/
def substL (x : S.Letter) : List S.Letter :=
  (S.sigT x.1).attach.map fun y => ⟨y.1, x.2.tail y.2⟩

theorem map_val_substL (x : S.Letter) : (S.substL x).map Subtype.val = S.sigT x.1 := by
  unfold substL
  rw [List.map_map]
  exact (List.attach_map_val (f := id)).trans (List.map_id _)

theorem map_val_substWord (l : List S.Letter) :
    (substWord S.substL l).map Subtype.val = substWord S.sigT (l.map Subtype.val) := by
  rw [substWord, substWord, List.map_flatMap, List.flatMap_map]
  congr 1
  funext x
  exact S.map_val_substL x

theorem map_val_iterate (j : ℕ) (l : List S.Letter) :
    ((substWord S.substL)^[j] l).map Subtype.val = (substWord S.sigT)^[j] (l.map Subtype.val) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, S.map_val_substWord]

/-- The finite set of output letters. -/
def Bs : Finset B := by
  classical exact Finset.univ.biUnion fun a => (S.ρ a).toFinset

/-- The finite set of labelled output letters. -/
def Ss [NeZero M] : Finset (B × ZMod M) := by
  classical exact S.Bs ×ˢ Finset.univ

/-- An encoding of labelled output letters as complex numbers, injective on `Ss`. -/
def enc [NeZero M] (p : B × ZMod M) : ℂ := by
  classical exact if h : p ∈ S.Ss then ((S.Ss.equivFin ⟨p, h⟩ : ℕ) : ℂ) else -1

theorem mem_Bs {b : B} {a : A} (h : b ∈ S.ρ a) : b ∈ S.Bs := by
  classical
  simp only [Bs, Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and]
  exact ⟨a, h⟩

theorem mem_Ss [NeZero M] {b : B} (h : b ∈ S.Bs) (r : ZMod M) : (b, r) ∈ S.Ss := by
  classical
  simp [Ss, h]

theorem enc_eq_iff [NeZero M] {p q : B × ZMod M} (hp : p ∈ S.Ss) : S.enc p = S.enc q ↔ p = q := by
  classical
  constructor
  · intro h
    unfold enc at h
    rw [dif_pos hp] at h
    by_cases hq : q ∈ S.Ss
    · rw [dif_pos hq] at h
      have h1 : ((S.Ss.equivFin ⟨p, hp⟩ : ℕ)) = ((S.Ss.equivFin ⟨q, hq⟩ : ℕ)) := by exact_mod_cast h
      have h2 := S.Ss.equivFin.injective (Fin.ext h1)
      exact congrArg Subtype.val h2
    · rw [dif_neg hq] at h
      have h3 := congrArg Complex.re h
      simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at h3
      have : (0 : ℝ) ≤ ((S.Ss.equivFin ⟨p, hp⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  · rintro rfl; rfl

/-- The output of a state: its labelled output block, encoded. -/
def outL [NeZero M] (x : S.Letter) : List ℂ := (cprimDO (S.ρ x.1.1) x.1.2).map S.enc

/-- The root as a state. -/
def startL : S.Letter := ⟨S.s0, Relation.ReflTransGen.refl⟩

theorem substL_start : S.substL S.startL = S.startL :: (S.substL S.startL).tail := by
  have h := S.map_val_substL S.startL
  have h2 : S.sigT S.startL.1 = S.s0 :: cprimDS S.ρ S.t (0 + ((S.ρ S.a0).length : ZMod M)) := by
    simp [startL, sigT, s0, S.hstart, cprimDS]
  rw [h2] at h
  cases hL : S.substL S.startL with
  | nil => rw [hL] at h; exact absurd h (by simp)
  | cons y L' =>
    rw [hL] at h
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.tail_cons, List.cons.injEq, and_true]
    exact Subtype.ext h.1

theorem length_iterate_ge (j : ℕ) (l : List A) :
    2 ^ j * l.length ≤ ((substWord S.σ)^[j] l).length := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    have : 2 * l.length ≤ (substWord S.σ l).length := by
      rw [substWord, List.length_flatMap]
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := S.hlen a
        omega
    calc 2 ^ (j + 1) * l.length = 2 ^ j * (2 * l.length) := by ring
      _ ≤ 2 ^ j * (substWord S.σ l).length := Nat.mul_le_mul_left _ this

theorem length_le_flatMap (l : List A) : l.length ≤ (l.flatMap S.ρ).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := List.length_pos_of_ne_nil (S.hne a)
    omega

theorem j_le_X (j : ℕ) : j ≤ (S.X j).length := by
  have h1 := S.length_iterate_ge j [S.a0]
  have h2 := S.length_le_flatMap ((substWord S.σ)^[j] [S.a0])
  have h3 := (Nat.lt_two_pow_self (n := j)).le
  simp only [List.length_singleton, mul_one] at h1
  unfold X; omega

theorem flatMap_outL [NeZero M] (l : List S.Letter) :
    l.flatMap S.outL = ((l.map Subtype.val).flatMap fun x => cprimDO (S.ρ x.1) x.2).map S.enc := by
  rw [List.map_flatMap, List.flatMap_map]
  rfl

theorem outWord_eq [NeZero M] (j : ℕ) :
    ((substWord S.substL)^[j] [S.startL]).flatMap S.outL = (cprimDO (S.X j) 0).map S.enc := by
  rw [S.flatMap_outL, S.map_val_iterate]
  have : [S.startL].map Subtype.val = cprimDS S.ρ [S.a0] (0 : ZMod M) := rfl
  rw [this, S.iterate_substWord_sigT, cprimDS_flatMap]
  rfl

/-- The residue-labelled presentation on the root component. -/
def pres [NeZero M] : MorphicPresentation where
  Letter := S.Letter
  subst := S.substL
  out := S.outL
  start := S.startL
  tail := (S.substL S.startL).tail
  subst_start := S.substL_start
  unbounded := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    rw [S.outWord_eq j, List.length_map, cprimDO_length]
    exact S.j_le_X j

theorem pres_outWord [NeZero M] (j : ℕ) : S.pres.outWord j = (cprimDO (S.X j) 0).map S.enc :=
  S.outWord_eq j

theorem pres_nonerasing [NeZero M] : S.pres.Nonerasing := by
  constructor
  · intro x h
    have h1 := S.map_val_substL x
    change S.substL x = [] at h
    rw [h, List.map_nil] at h1
    have h2 := congrArg List.length h1
    simp only [List.length_nil, sigT, cprimDS_length] at h2
    have := S.hlen x.1.1
    omega
  · intro x h
    change S.outL x = [] at h
    simp only [outL, List.map_eq_nil_iff] at h
    have h2 := congrArg List.length h
    simp only [cprimDO_length, List.length_nil] at h2
    exact S.hne x.1.1 (List.eq_nil_of_length_eq_zero h2)

/-- Paper, proof of c:primitive-means: the root component of the residue graph is
primitive ("There is therefore a common length `q` joining every ordered pair in each
component"). -/
theorem pres_primitive [NeZero M] : S.pres.Primitive := by
  classical
  have hback : ∀ x : S.Letter, ∃ n, S.s0 ∈ (substWord S.sigT)^[n] [x.1] :=
    fun x => S.rtg_iff.mp (S.rtg_symm x.2)
  have hfwd : ∀ y : S.Letter, ∃ n, y.1 ∈ (substWord S.sigT)^[n] [S.s0] :=
    fun y => S.rtg_iff.mp y.2
  choose n1 hn1 using hback
  choose n2 hn2 using hfwd
  set D1 := (Finset.univ : Finset S.Letter).sup n1
  set D2 := (Finset.univ : Finset S.Letter).sup n2
  refine ⟨D1 + D2 + 1, by omega, fun (x y : S.Letter) => ?_⟩
  have hx : n1 x ≤ D1 := Finset.le_sup (f := n1) (Finset.mem_univ x)
  have hy : n2 y ≤ D2 := Finset.le_sup (f := n2) (Finset.mem_univ y)
  have h1 := S.mem_iter_trans (hn1 x) (S.s0_mem_iter (D1 + D2 + 1 - n1 x - n2 y))
  have h2 := S.mem_iter_trans h1 (hn2 y)
  rw [show n2 y + (D1 + D2 + 1 - n1 x - n2 y + n1 x) = D1 + D2 + 1 by omega] at h2
  have h3 : y ∈ (substWord S.substL)^[D1 + D2 + 1] [x] := by
    rw [← List.mem_map_of_injective Subtype.val_injective, S.map_val_iterate]
    simpa using h2
  exact h3

theorem pres_word [NeZero M] (j m : ℕ) (hm : m < (S.X j).length) :
    S.pres.word m = S.enc ((S.X j)[m], (m : ZMod M)) := by
  have hk : m < (S.pres.outWord j).length := by
    rw [S.pres_outWord, List.length_map, cprimDO_length]; exact hm
  rw [S.pres.word_eq_getD hk, S.pres_outWord, List.getD_eq_getElem _ _ (by simpa using hm),
    List.getElem_map, cprimDO_getElem]
  simp

theorem X_mem_Bs (j m : ℕ) (hm : m < (S.X j).length) : (S.X j)[m] ∈ S.Bs := by
  have h := List.getElem_mem hm
  unfold X at h
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h
  exact S.mem_Bs ha

end CPrimSys

/-- The number of `n < Y` with `s + n ≡ c (mod M)` at which the word `X` shows the pattern `p`
at position `s + n`. -/
def cprimCount {B : Type*} {M K : ℕ} (X : List B) (s Y : ℕ) (p : Fin K → B) (c : ZMod M) : ℕ := by
  classical exact ((Finset.range Y).filter fun n =>
    (((s + n : ℕ) : ZMod M) = c) ∧ ∀ i : Fin K, X[s + n + i]? = some (p i)).card

namespace CPrimSys

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type*} {M : ℕ} (S : CPrimSys A B M)

/-- Paper, proof of c:primitive-means ("This proves convergence uniformly in its origin"):
the pattern frequencies on a fixed progression class of the reference words `X_j` are
uniformly Cauchy, uniformly in the level `j` and the origin `s`. -/
theorem band [NeZero M] (K : ℕ) (hK : 1 ≤ K) (p : Fin K → B) (c : ZMod M) (ε : ℝ)
    (hε : 0 < ε) : ∃ H₀ : ℕ, ∃ lo : ℝ, ∀ j s Y : ℕ, H₀ ≤ Y → s + Y + K ≤ (S.X j).length →
      lo ≤ (cprimCount (S.X j) s Y p c : ℝ) / Y ∧
      (cprimCount (S.X j) s Y p c : ℝ) / Y ≤ lo + ε := by
  classical
  set Q : (Fin K → ℂ) → Prop := fun z => ∀ i : Fin K, z i = S.enc (p i, c + ((i : ℕ) : ZMod M))
  obtain ⟨H₀, lo, hb⟩ := cprim_window_band S.pres S.pres_nonerasing S.pres_primitive K hK Q ε hε
  refine ⟨H₀, lo, fun j s Y hY hlen => ?_⟩
  set x : S.pres.OrbitClosure :=
    ⟨seqShift^[s] S.pres.word, subset_closure ⟨s, rfl⟩⟩ with hx
  have heq : windowCount K Q (seg x.1 (Y + K - 1)) = cprimCount (S.X j) s Y p c := by
    unfold windowCount cprimCount
    rw [seg_length, show Y + K - 1 + 1 - K = Y by omega]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hn => ?_
    have hwin : ∀ i : Fin K, window K (seg x.1 (Y + K - 1)) n i =
        S.enc ((S.X j)[s + n + i]'(by omega), ((s + n + i : ℕ) : ZMod M)) := by
      intro i
      have hi := i.2
      unfold window seg
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      simp only [hx, seqShift_iterate]
      rw [S.pres_word j (n + i + s) (by omega)]
      congr 2 <;> simp only [show n + i + s = s + n + i by ring]
    simp only [Q, hwin]
    constructor
    · intro h
      have hfun : ∀ i : Fin K, (S.X j)[s + n + i]? = some (p i) ∧
          ((s + n + i : ℕ) : ZMod M) = c + ((i : ℕ) : ZMod M) := by
        intro i
        have := (S.enc_eq_iff (S.mem_Ss (S.X_mem_Bs j _ (by omega)) _)).mp (h i)
        rw [Prod.mk.injEq] at this
        refine ⟨?_, this.2⟩
        rw [List.getElem?_eq_getElem (by omega), this.1]
      refine ⟨?_, fun i => (hfun i).1⟩
      have := (hfun ⟨0, hK⟩).2
      simpa using this
    · rintro ⟨h1, h2⟩ i
      rw [S.enc_eq_iff (S.mem_Ss (S.X_mem_Bs j _ (by omega)) _), Prod.mk.injEq]
      have h3 := h2 i
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h3
      refine ⟨h3, ?_⟩
      rw [← h1]; push_cast; ring
  have := hb x Y hY
  rw [heq] at this
  exact this

end CPrimSys

end

end GelfondSarnak.PisotNumeration
