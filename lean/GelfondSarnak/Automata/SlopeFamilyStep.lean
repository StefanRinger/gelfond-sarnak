import GelfondSarnak.Automata.SlopeFamilyGroup

/-!
# The block step and the block action of a family choice

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Actual block inputs and common
outgoing data": "Thus all highest `L` digits and outgoing carries at each label are independent of
the family, the control and the lower choice. All outgoing images are fixed by the corresponding
resets."

For the reference label the control word ends at the distinguished image, followed by one zero
and the high digits of `c v`, so its exit and carry are common. For the other label the reset word
sits in its top digits (`SlopeOtherCut`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The common upper part of all reference words: one zero and the high digits of `B = c v`. -/
def slopePadding {q : ℕ} (hq : 2 ≤ q) (R B : ℕ) : List (Fin q) :=
  ⟨0, by omega⟩ :: fixedLSDWord (by omega) R (B % q ^ R)

namespace SlopeFamily

variable {q a : ℕ} (φ : SlopeFamily q a)

/-- Paper: b:two-slopes. A splitting of the reference value into a low value below the cut
and a control word gives the literal word and the outgoing carry. -/
theorem main_split (hq : 2 ≤ q) {c k b R v : ℕ} (hc : 1 ≤ c) (hb : φ.ell + φ.len + 1 + R = b)
    (s f : Bool) (r : ℕ) (I : CubeVertex a) (hk : φ.u s % c = k)
    (n' : ℕ) (ctrl' : List (Fin q)) (hlen' : ctrl'.length = φ.len) (hn' : n' < q ^ φ.ell)
    (hsplit : q ^ φ.ell * lsdWordValue ctrl' + n' = q ^ φ.ell * φ.u s + φ.low c k f I r) :
    fixedLSDWord (q := q) (by omega) b (slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 r I) =
        fixedLSDWord (by omega) φ.ell n' ++ (ctrl' ++ slopePadding hq R (c * v)) ∧
      slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 r I / q ^ b = (c * v) / q ^ R := by
  have h := φ.main_total hc k (q ^ (b - R)) v s f r I hk
  rw [add_assoc, ← hsplit] at h
  rw [h]
  exact ⟨φ.main_word hq hb (c * v) n' ctrl' hlen' hn', φ.main_quotient hq hb (c * v) n' ctrl' hlen' hn'⟩

end SlopeFamily

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- A splitting of every reference value of a family into a low value and a control word that
ends at the distinguished image. -/
def SlopeMainSplit {a : ℕ} (φ : SlopeFamily q a) (c k : ℕ) (carry : CubeVertex a → ℕ) : Prop :=
  ∀ (f s : Bool) (I : CubeVertex a), ∃ (n' : ℕ) (ctrl' : List (Fin q)),
    ctrl'.length = φ.len ∧ n' < q ^ φ.ell ∧ (∀ V : Image (M := M), F.act V ctrl' = F.baseImage) ∧
      q ^ φ.ell * lsdWordValue ctrl' + n' = q ^ φ.ell * φ.u s + φ.low c k f I (carry I)

/-- Paper: b:two-slopes. The block action of a family choice, with the literal inputs. -/
theorem slopeBlockAction_input (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c d k b R v : ℕ}
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b)) (f s : Bool)
    (hlead : φ.lead c k (q ^ (b - R)) v s < q ^ b) (hinc : ∀ i, φ.inc f i < q ^ b) :
    F.slopeBlockAction F' hq c d b state β (φ.input hq c k b R v f s) =
      (F.wordChoice state.1 (fun I => fixedLSDWord (q := q) (by omega) b
          (slopeTotal c (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) 0 (state.2.2.1 I).val I)),
        fun _ => F'.wordChoice state.2.1 (fun I => fixedLSDWord (q := q) (by omega) b
          (slopeTotal d (φ.lead c k (q ^ (b - R)) v s) (φ.inc f) β.val (state.2.2.2 I).val I))) := by
  unfold slopeBlockAction fullWordChoice
  rw [φ.input_fst hq f s hlead, φ.input_snd hq f s hinc]

/-- Paper: b:two-slopes. The outgoing data of every family choice: both labels leave at
fixed images, and the carries are `⌊c v / q^R⌋` and `⌊(β + d v q^{b-R}) / q^b⌋`. -/
theorem slopeBlockStep_input (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c d k b v ρ : ℕ}
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b))
    (hcut : F'.SlopeOtherCut φ c d k b v β.val ρ (fun I => (state.2.2.2 I).val))
    (hres : ∀ s, φ.u s % c = k) (hv : v < q ^ (F'.word.length + 1))
    (hinc : ∀ f i, φ.inc f i < q ^ b)
    (hsplit : F.SlopeMainSplit φ c k (fun I => (state.2.2.1 I).val)) (f s : Bool) :
    let ν := φ.input hq c k b (F'.word.length + 1) v f s
    (F.slopeBlockStep F' hq c d b state β ν).1 =
        (fun _ => F.act F.baseImage (slopePadding hq (F'.word.length + 1) (c * v))) ∧
      (F.slopeBlockStep F' hq c d b state β ν).2.1 = (fun _ => F'.baseImage) ∧
      (∀ I, ((F.slopeBlockStep F' hq c d b state β ν).2.2.1 I).val =
        (c * v) / q ^ (F'.word.length + 1)) ∧
      (∀ I, ((F.slopeBlockStep F' hq c d b state β ν).2.2.2 I).val =
        (β.val + (d * v) * q ^ (b - (F'.word.length + 1))) / q ^ b) := by
  intro ν
  have hlead : φ.lead c k (q ^ (b - (F'.word.length + 1))) v s < q ^ b :=
    φ.lead_lt hq hcut.hc hcut.total hcut.hA hcut.hcl hcut.hk hv s
  have h1 : ν.1.val = φ.lead c k (q ^ (b - (F'.word.length + 1))) v s := φ.input_fst hq f s hlead
  have h2 : (fun i => (ν.2 i).val) = φ.inc f := φ.input_snd hq f s (hinc f)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext I
    obtain ⟨n', ctrl', hlen', hn', hexit, hsp⟩ := hsplit f s I
    have hw := (φ.main_split hq hcut.hc hcut.total s f (state.2.2.1 I).val I (hres s) n' ctrl'
      hlen' hn' hsp (v := v)).1
    change F.act (state.1 I) (fixedLSDWord _ b (slopeTotal c ν.1.val (fun i => (ν.2 i).val) 0
      (state.2.2.1 I).val I)) = _
    rw [h1, h2, hw, F.act_append, F.act_append, hexit]
  · funext I
    change F'.act (state.2.1 I) (fixedLSDWord _ b (slopeTotal d ν.1.val (fun i => (ν.2 i).val)
      β.val (state.2.2.2 I).val I)) = _
    rw [h1, h2]
    exact hcut.exit hq f s I _
  · intro I
    obtain ⟨n', ctrl', hlen', hn', _, hsp⟩ := hsplit f s I
    have hq' := (φ.main_split hq hcut.hc hcut.total s f (state.2.2.1 I).val I (hres s) n' ctrl'
      hlen' hn' hsp (v := v)).2
    change slopeQuotient (q ^ b) c ν.1.val (fun i => (ν.2 i).val) 0 (state.2.2.1 I).val I = _
    rw [slopeQuotient, h1, h2, hq']
  · intro I
    change slopeQuotient (q ^ b) d ν.1.val (fun i => (ν.2 i).val) β.val (state.2.2.2 I).val I = _
    rw [slopeQuotient, h1, h2]
    exact (hcut.split hq f s I).1

/-- Paper: b:two-slopes. The flat comparison of a family cancels the other label. -/
theorem slope_foreign_flat_one (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c d k b v ρ : ℕ}
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b))
    (hcut : F'.SlopeOtherCut φ c d k b v β.val ρ (fun I => (state.2.2.2 I).val))
    (hv : v < q ^ (F'.word.length + 1)) (hinc : ∀ f i, φ.inc f i < q ^ b)
    {C : Type*} (actions : C → F.FramedControlGroup (fun _ : Unit => F') a)
    (select : Bool → Bool → C)
    (hsel : ∀ f s, actions (select f s) =
      F.slopeBlockAction F' hq c d b state β (φ.input hq c k b (F'.word.length + 1) v f s)) :
    ((actions (select false true)).2 * ((actions (select false false)).2)⁻¹) *
      ((actions (select true true)).2 * ((actions (select true false)).2)⁻¹)⁻¹ = 1 := by
  have hlead : ∀ s, φ.lead c k (q ^ (b - (F'.word.length + 1))) v s < q ^ b :=
    fun s => φ.lead_lt hq hcut.hc hcut.total hcut.hA hcut.hcl hcut.hk hv s
  simp only [hsel, F.slopeBlockAction_input F' hq φ state β _ _ (hlead _) (hinc _)]
  funext o
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  exact hcut.flat_one hq state.2.1

end ResetFrame

end

end GelfondSarnak.Automata
