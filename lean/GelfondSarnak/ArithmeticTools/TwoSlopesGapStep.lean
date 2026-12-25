import GelfondSarnak.ArithmeticTools.TwoSlopesGapFamilies

/-!
# Block inputs of a family choice for all labels

Paper, proof of Lemma `b:two-slopes`, paragraph "Actual block inputs and common outgoing data":
"Take the integers `ν_0 = v q^{b-R} + ⌊(A + Z u)/c⌋`, `ν_i = ⌊P_i / c⌋`." For a family with its
structural facts (`TSFamilyBasic`):

* `tsWord_input`, `tsCarry_input`: the words and carries of the multi-slope pipeline at the
  literal inputs;
* `tsFamily_foreign_flat`: at a nonreference label with the top and middle tests, "taking the left
  quotient of the two controls cancels the lower permutations exactly […] Dividing by its flat
  counterpart cancels the other labels completely";
* `tsFamily_main_word`: the reference word is the low word, the control word ending at the
  distinguished image, and the common padding `0 · (c v mod q^R)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata
open GelfondSarnak.Automata.ResetFrame

/-- The slope profile of `b:two-slopes` on the labels `{j // j ≠ j₀} ⊕ O'`: reference slope `c`,
the other labels of the first kind slope `c`, the labels of the second kind slope `d`. -/
def tsTwoProfile {s : ℕ} (j₀ : Fin s) (O' : Type*) (c d : ℕ) (hdc : d ≤ c) :
    SlopeProfile ({j : Fin s // j ≠ j₀} ⊕ O') where
  main := c
  foreign := Sum.elim (fun _ => c) (fun _ => d)
  foreign_le := by
    rintro (j | j)
    · exact le_rfl
    · exact hdc

section Inputs

variable {q a : ℕ} {φ : SlopeFamily q a} {c k b R : ℕ}

theorem tsWord_input (h : TSFamilyBasic φ c k b R) (hq : 2 ≤ q) {v : ℕ} (hv : v < q ^ R)
    (e D r : ℕ) (f s : Bool) (ω : CubeVertex a) :
    tsWord hq b e (φ.input hq c k b R v f s) D r ω =
      fixedLSDWord (by omega) b (slopeTotal e (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) D r ω) := by
  unfold tsWord
  rw [φ.input_fst hq f s (h.lead_lt hq hv s), φ.input_snd hq f s (h.hinc f)]

theorem tsCarry_input (h : TSFamilyBasic φ c k b R) (hq : 2 ≤ q) {v : ℕ} (hv : v < q ^ R)
    {C e : ℕ} (hec : e ≤ C) (D : Fin (q ^ b)) (r : SlopeCarry a C) (f s : Bool)
    (ω : CubeVertex a) :
    (tsCarry (pow_pos (by omega : 0 < q) b) C e hec (φ.input hq c k b R v f s) D r ω).val =
      slopeTotal e (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) D.val r.val ω / q ^ b := by
  rw [tsCarry_val, slopeQuotient, φ.input_fst hq f s (h.lead_lt hq hv s),
    φ.input_snd hq f s (h.hinc f)]

end Inputs

section Foreign

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- Paper, proof of `b:two-slopes`: the flat comparison of a family cancels a nonreference
label of slope `e ≤ c` whose top and middle tests hold. -/
theorem tsFamily_foreign_flat (hq : 2 ≤ q) {a : ℕ} {φ : SlopeFamily q a} {c k b R : ℕ}
    (h : TSFamilyBasic φ c k b R) (L : ℕ) (hLR : L ≤ R) (hLell : L ≤ φ.ell) {e : ℕ}
    (hec : e ≤ c) (D v : ℕ)
    (htop : TSTopGood F.resetDigits (by omega) R L ((D / q ^ (b - R) + e * v) % q ^ R))
    (xmax : ℕ) (hmid : TSMidGood F.resetDigits (by omega) φ.ell L xmax (D + e * φ.e₀ c k))
    (r : CubeVertex a → ℕ) (hx : ∀ f I, e * ∑ i ∈ I, φ.inc f i + r I ≤ xmax)
    (incoming : CubeVertex a → Image (M := M)) :
    let W : Bool → Bool → CubeVertex a → List (Fin q) := fun f s I =>
      fixedLSDWord (by omega) b (slopeTotal e (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) D (r I) I)
    (F.wordChoice incoming (W false true) * (F.wordChoice incoming (W false false))⁻¹) *
      (F.wordChoice incoming (W true true) * (F.wordChoice incoming (W true false))⁻¹)⁻¹ = 1 := by
  intro W
  have hq0 : 0 < q := by omega
  have hRb : R ≤ b := by have := h.total; omega
  have hell : φ.ell ≤ b - R := by have := h.total; omega
  have hZ₀ : q ^ (φ.ell - L) ≤ q ^ φ.ell := Nat.pow_le_pow_right hq0 (by omega)
  have hxZ : ∀ f I, e * ∑ i ∈ I, φ.inc f i + r I < q ^ φ.ell := fun f I => by
    have h1 := hx f I
    have h2 := hmid.2
    generalize (D + e * φ.e₀ c k) % q ^ (φ.ell - L) = w at h2
    omega
  have key := (tsForeign_protected F hq b R L φ.ell hLR hRb hLell hell D e v (e * φ.e₀ c k) xmax
    htop hmid (fun s => e * (φ.u s / c)) (fun f I => e * ∑ i ∈ I, φ.inc f i + r I) hx
    (fun s f I => h.foreign_var_lt hq hec s _ (hxZ f I))
    (fun f s I => slopeTotal e (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) D (r I) I)
    (fun f s I => TSFamilyBasic.foreign_total e D v s f (r I) I)).2.2 incoming
  exact key

/-- Paper, proof of `b:two-slopes`: under the top test, the label leaves all choices of all
families at one image with one carry. The choices are indexed by an arbitrary type `C`; each
carries a family with its structural facts and a bound below the cut for its variation. -/
theorem tsFamilies_foreign_outgoing (hq : 2 ≤ q) {a : ℕ} {C : Type*} (φ : C → SlopeFamily q a)
    (k : C → ℕ) {c b R : ℕ} (h : ∀ x, TSFamilyBasic (φ x) c (k x) b R) (L : ℕ) (hLR : L ≤ R)
    (hRb : R ≤ b) {e : ℕ} (hec : e ≤ c) (D v : ℕ)
    (htop : TSTopGood F.resetDigits (by omega) R L ((D / q ^ (b - R) + e * v) % q ^ R))
    (r : CubeVertex a → ℕ)
    (hx : ∀ x f I, e * ∑ i ∈ I, (φ x).inc f i + r I < q ^ (φ x).ell) :
    (∃ V : Image (M := M), ∀ x f s I (U : Image (M := M)),
        F.act U (fixedLSDWord (by omega) b
          (slopeTotal e ((φ x).lead c (k x) (q ^ (b - R)) v s) ((φ x).inc f) D (r I) I)) = V) ∧
      (∀ x f s I, slopeTotal e ((φ x).lead c (k x) (q ^ (b - R)) v s) ((φ x).inc f) D (r I) I /
        q ^ b = (D / q ^ (b - R) + e * v) / q ^ R) := by
  have key := tsForeign_outgoing F hq (C := C × Bool × Bool × CubeVertex a) b R L hLR hRb D e v htop
    (fun y => e * (φ y.1).e₀ c (k y.1) + q ^ (φ y.1).ell * (e * ((φ y.1).u y.2.2.1 / c)) +
      (e * ∑ i ∈ y.2.2.2, (φ y.1).inc y.2.1 i + r y.2.2.2))
    (fun y => (h y.1).foreign_var_lt hq hec y.2.2.1 _ (hx y.1 y.2.1 y.2.2.2))
    (fun y => slopeTotal e ((φ y.1).lead c (k y.1) (q ^ (b - R)) v y.2.2.1) ((φ y.1).inc y.2.1) D
      (r y.2.2.2) y.2.2.2)
    (fun y => TSFamilyBasic.foreign_total e D v y.2.2.1 y.2.1 (r y.2.2.2) y.2.2.2)
  obtain ⟨⟨V, hV⟩, hdiv⟩ := key
  exact ⟨⟨V, fun x f s I U => hV (x, f, s, I) U⟩, fun x f s I => hdiv (x, f, s, I)⟩

end Foreign


section Main

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- Copy of `Automata.ResetFrame.slope_image_tuple_mem` for an arbitrary foreign part: the vertex
tuple of an edge family lies in the main part of the comparison group of any actions whose main
part is the literal reference word choice and whose foreign part cancels on the flat comparison. -/
theorem ts_image_tuple_mem (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c k b R v : ℕ}
    (hbasic : TSFamilyBasic φ c k b R) (incoming : CubeVertex a → Image (M := M))
    (rc : CubeVertex a → ℕ) (j : Fin q) (loop : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage) (g : F.transitionGroup)
    (hg : F.groupTransition F.baseImage loop = g) (res : Bool → List (Fin q))
    (hresloop : ∀ s, F.IsIdentityLoop (res s))
    (hctrl : ∀ s, φ.ctrl s = (if s then F.imageControlRight j loop
      else F.imageControlLeft ⟨0, by omega⟩ loop) ++ res s)
    (p : ℕ) (T : CubeVertex a) (images : ℕ → Image (M := M))
    (hlowlt : ∀ f I, φ.low c k f I (rc I) < q ^ φ.ell)
    (himg : ∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) φ.ell
      (φ.low c k false I (rc I))) = (images (p - T.card + (T ∩ I).card)).val)
    (hflat : ∀ I, M.image Finset.univ (fixedLSDWord (q := q) (by omega) φ.ell
      (φ.low c k true I (rc I))) = (images (p - T.card)).val)
    {C H : Type*} [Group H] (actions : C → (CubeVertex a → F.transitionGroup) × H)
    (select : Bool → Bool → C)
    (hsel : ∀ f s, (actions (select f s)).1 = F.wordChoice incoming (fun I =>
      fixedLSDWord (by omega) b (slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 (rc I) I)))
    (hforeign : ((actions (select false true)).2 * ((actions (select false false)).2)⁻¹) *
      ((actions (select true true)).2 * ((actions (select true false)).2)⁻¹)⁻¹ = 1) :
    vertexComparisonTuple (fun i =>
      (F.groupTransition F.baseImage (slopePadding hq R (c * v)) * g) *
        F.groupTransition (images i) [j] *
        (F.groupTransition F.baseImage (slopePadding hq R (c * v)) * g)⁻¹)
      p T ∈ mainChoiceComparisonGroup actions := by
  apply F.image_vertex_tuple_mem_choice_group actions select ⟨0, by omega⟩ j loop
    (slopePadding hq R (c * v)) hloop g hg p T images incoming
    (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k false I (rc I)))
    (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k true I (rc I)))
    himg hflat _ hforeign
  intro f s
  rw [hsel]
  funext I
  show F.groupTransition (incoming I) _ = F.groupTransition (incoming I) _
  beta_reduce
  have hsp := φ.main_split hq hbasic.hc hbasic.total s f (rc I) I (hbasic.hres s)
    (φ.low c k f I (rc I)) (φ.ctrl s) (φ.ctrl_length s) (hlowlt f I) rfl (v := v)
  rw [hsp.1, hctrl s]
  have hhead : ∀ V : Image (M := M), F.act V (if s then F.imageControlRight j loop
      else F.imageControlLeft ⟨0, by omega⟩ loop) = F.baseImage := by
    intro V
    cases s
    · exact (F.imageControl_outgoing ⟨0, by omega⟩ j loop hloop V).1
    · exact (F.imageControl_outgoing ⟨0, by omega⟩ j loop hloop V).2
  rw [(F.residue_control_congr (incoming I) _ _ (res s) _ hhead (hresloop s)).1]
  cases f <;> rfl

/-- Copy of `Automata.ResetFrame.slope_carry_tuple_mem` for an arbitrary foreign part: the carry
tuple of a carry family lies in the main part of the comparison group. -/
theorem ts_carry_tuple_mem (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c k b R v : ℕ}
    (hbasic : TSFamilyBasic φ c k b R) (incoming : CubeVertex a → Image (M := M))
    (rc : CubeVertex a → ℕ) (j : ℕ) (hj : j + 1 ≤ q) (loop : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (res : Bool → List (Fin q)) (hresloop : ∀ s, F.IsIdentityLoop (res s))
    (hctrl : ∀ s, φ.ctrl s = F.carryControlWord hq (if s then j else 0) loop ++ res s)
    (hfull : q ^ φ.ell ≤ φ.low c k false Finset.univ (rc Finset.univ) ∧
      φ.low c k false Finset.univ (rc Finset.univ) < 2 * q ^ φ.ell)
    (hother : ∀ f I, (f = true ∨ I ≠ Finset.univ) → φ.low c k f I (rc I) < q ^ φ.ell)
    {C H : Type*} [Group H] (actions : C → (CubeVertex a → F.transitionGroup) × H)
    (select : Bool → Bool → C)
    (hsel : ∀ f s, (actions (select f s)).1 = F.wordChoice incoming (fun I =>
      fixedLSDWord (by omega) b (slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 (rc I) I)))
    (hforeign : ((actions (select false true)).2 * ((actions (select false false)).2)⁻¹) *
      ((actions (select true true)).2 * ((actions (select true false)).2)⁻¹)⁻¹ = 1) :
    F.carryVertexTuple hq j loop (slopePadding hq R (c * v)) incoming
      (fun I => fixedLSDWord (q := q) (by omega) φ.ell
        (φ.low c k false I (rc I) - if I = Finset.univ then q ^ φ.ell else 0))
      (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k true I (rc I))) ∈
      mainChoiceComparisonGroup actions := by
  apply F.carry_vertex_tuple_mem_choice_group hq actions select j loop
    (slopePadding hq R (c * v)) incoming _ _ _ hforeign
  intro f s
  rw [hsel]
  funext I
  show F.groupTransition (incoming I) _ = F.groupTransition (incoming I) _
  beta_reduce
  have hexit0 : ∀ x (V : Image (M := M)), F.act V (F.carryControlWord hq x loop) = F.baseImage :=
    fun x V => F.carryControlWord_outgoing hq x loop hloop V
  by_cases hfI : f = false ∧ I = Finset.univ
  · obtain ⟨rfl, rfl⟩ := hfI
    have hval := F.carryControl_res_value hq (if s then j else 0)
      (ResetFrame.select_digit_lt (q := q) j hj hq s) loop (res s)
    have hlen' : (F.carryControlWord hq ((if s then j else 0) + 1) loop ++ res s).length =
        φ.len := by
      rw [← φ.ctrl_length s, hctrl s]
      exact F.carryControl_res_length hq _ _ loop (res s)
    have hsp := φ.main_split hq hbasic.hc hbasic.total s false (rc Finset.univ)
      Finset.univ (hbasic.hres s) (φ.low c k false Finset.univ (rc Finset.univ) - q ^ φ.ell)
      (F.carryControlWord hq ((if s then j else 0) + 1) loop ++ res s) hlen' (by omega)
      (by
        rw [hval, ← hctrl s]
        change q ^ φ.ell * (φ.u s + 1) + _ = _
        rw [mul_add, mul_one]
        omega) (v := v)
    rw [hsp.1, (F.residue_control_congr (incoming Finset.univ) _ _ (res s) _ (hexit0 _)
      (hresloop s)).1]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · have hor : f = true ∨ I ≠ Finset.univ := by
      rcases f with _ | _
      · exact Or.inr (fun h => hfI ⟨rfl, h⟩)
      · exact Or.inl rfl
    have hsp := φ.main_split hq hbasic.hc hbasic.total s f (rc I) I (hbasic.hres s)
      (φ.low c k f I (rc I)) (φ.ctrl s) (φ.ctrl_length s) (hother f I hor) rfl (v := v)
    rw [hsp.1, hctrl s, (F.residue_control_congr (incoming I) _ _ (res s) _ (hexit0 _)
      (hresloop s)).1]
    rcases f with _ | _
    · have hI : I ≠ Finset.univ := by simpa using hor
      simp only [Bool.false_eq_true, ↓reduceIte, hI, Nat.sub_zero, add_zero]
    · simp only [↓reduceIte, add_zero]

/-- Paper, proof of `b:two-slopes`: the reference label of a family choice leaves at the image
of the common padding with the common carry `⌊c v / q^R⌋`. -/
theorem ts_main_exit (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c k b R v : ℕ}
    (hbasic : TSFamilyBasic φ c k b R) (rc : CubeVertex a → ℕ)
    (hsplit : F.SlopeMainSplit φ c k rc) (f s : Bool) (I : CubeVertex a)
    (U : Image (M := M)) :
    F.act U (fixedLSDWord (by omega) b (slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0
        (rc I) I)) = F.act F.baseImage (slopePadding hq R (c * v)) ∧
      slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 (rc I) I / q ^ b =
        c * v / q ^ R := by
  obtain ⟨n', ctrl', hlen', hn', hexit, hsp⟩ := hsplit f s I
  have h := φ.main_split hq hbasic.hc hbasic.total s f (rc I) I (hbasic.hres s) n' ctrl' hlen'
    hn' hsp (v := v)
  refine ⟨?_, h.2⟩
  rw [h.1, F.act_append, F.act_append, hexit]

end Main

end GelfondSarnak.ArithmeticTools
