import GelfondSarnak.Automata.SlopeFamilyWords
import GelfondSarnak.Automata.ChoiceComparisons

/-!
# Block inputs of a comparison family: the other label and the outgoing data

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Actual block inputs and common
outgoing data": "At a slope-`d` label […] Test (2) and `d/c ≤ 1` yield the identical conclusion
there, with the upper input getting the additional integer `d(u-k)/c` above the cut. In each case
taking the left quotient of the two controls cancels the lower permutations exactly. The quotient
at any of these other labels is independent of the lower choice. Dividing by its flat counterpart
cancels the other labels completely." and "Thus all highest `L` digits and outgoing carries at each
label are independent of the family, the control and the lower choice."

* `SlopeFamily.input`: the block input of a choice;
* `SlopeFamily.other_word_exit`, `SlopeFamily.other_quotient`: the other label leaves at the
  distinguished image with a common carry;
* `SlopeFamily.other_flat_one`: the flat comparison cancels the other label completely.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace SlopeFamily

variable {q a : ℕ} (φ : SlopeFamily q a)

/-- The block input of the choice `(f, s)` (reduced modulo `q^b` for typing only). -/
def input (hq : 2 ≤ q) (c k b R v : ℕ) (f s : Bool) : CarryInput a (q ^ b) :=
  (⟨φ.lead c k (q ^ (b - R)) v s % q ^ b, Nat.mod_lt _ (pow_pos (by omega) b)⟩,
    fun i => ⟨φ.inc f i % q ^ b, Nat.mod_lt _ (pow_pos (by omega) b)⟩)

/-- Paper: b:two-slopes. The leading input lies in the block: the variations are below
`q^{b-R}` ("They are in `[0, q^b)` because the variations in slope-`c` units, including incoming
carries, are nonnegative and at most `q^{b-R-2} + O_a(C_0) < q^{b-R}`"). -/
theorem lead_var_lt (hq : 2 ≤ q) {c b R : ℕ} (hc : 1 ≤ c) (hb : φ.ell + φ.len + 1 + R = b)
    (hA : φ.A + c ≤ q ^ φ.ell) (hcl : c + 1 ≤ q ^ φ.len) {k : ℕ} (hk : k < c) (s : Bool) :
    φ.e₀ c k + q ^ φ.ell * (φ.u s / c) < q ^ (b - R) := by
  have hq0 : 0 < q := by omega
  have hbR : b - R = φ.ell + φ.len + 1 := by omega
  have he := (φ.e₀_bounds hc k).2
  have hu : φ.u s < q ^ φ.len := by
    have h := lsdWordValue_lt hq (φ.ctrl s)
    rwa [φ.ctrl_length s] at h
  have h1 : φ.e₀ c k ≤ c * φ.e₀ c k := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : φ.u s / c ≤ φ.u s := Nat.div_le_self _ _
  have h3 : q ^ φ.ell * (φ.u s / c) ≤ q ^ φ.ell * φ.u s := Nat.mul_le_mul_left _ h2
  have h4 : q ^ φ.ell * k ≤ q ^ φ.ell * c := Nat.mul_le_mul_left _ hk.le
  have h5 : q ^ φ.ell * (φ.u s + 1) ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hu
  have h6 : q ^ φ.ell * (c + 1) ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hcl
  have h7 : q ^ φ.ell * q ^ φ.len * 2 ≤ q ^ φ.ell * q ^ φ.len * q := Nat.mul_le_mul_left _ hq
  have h8 : q ^ (b - R) = q ^ φ.ell * q ^ φ.len * q := by rw [hbR, pow_add, pow_add, pow_one]
  have e5 : q ^ φ.ell * (φ.u s + 1) = q ^ φ.ell * φ.u s + q ^ φ.ell := by ring
  have e6 : q ^ φ.ell * (c + 1) = q ^ φ.ell * c + q ^ φ.ell := by ring
  rw [h8]
  omega

/-- Paper: b:two-slopes. The variation of the other label stays below `q^{b-R}`. -/
theorem other_var_lt (hq : 2 ≤ q) {c d b R : ℕ} (hc : 1 ≤ c) (hdc : d ≤ c)
    (hb : φ.ell + φ.len + 1 + R = b) (hA : φ.A + c ≤ q ^ φ.ell) (hcl : c + 1 ≤ q ^ φ.len)
    {k : ℕ} (hk : k < c) (s : Bool) (X : ℕ) (hX : X < q ^ φ.ell) :
    d * φ.e₀ c k + X + q ^ φ.ell * (d * (φ.u s / c)) < q ^ (b - R) := by
  have hq0 : 0 < q := by omega
  have hbR : b - R = φ.ell + φ.len + 1 := by omega
  have he := (φ.e₀_bounds hc k).2
  have hu : φ.u s < q ^ φ.len := by
    have h := lsdWordValue_lt hq (φ.ctrl s)
    rwa [φ.ctrl_length s] at h
  have h1 : d * φ.e₀ c k ≤ c * φ.e₀ c k := Nat.mul_le_mul_right _ hdc
  have h2 : d * (φ.u s / c) ≤ φ.u s := by
    calc d * (φ.u s / c) ≤ c * (φ.u s / c) := Nat.mul_le_mul_right _ hdc
      _ ≤ φ.u s := Nat.mul_div_le _ _
  have h3 : q ^ φ.ell * (d * (φ.u s / c)) ≤ q ^ φ.ell * φ.u s := Nat.mul_le_mul_left _ h2
  have h4 : q ^ φ.ell * k ≤ q ^ φ.ell * c := Nat.mul_le_mul_left _ hk.le
  have h5 : q ^ φ.ell * (φ.u s + 1) ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hu
  have h6 : q ^ φ.ell * (c + 1) ≤ q ^ φ.ell * q ^ φ.len := Nat.mul_le_mul_left _ hcl
  have h7 : q ^ φ.ell * q ^ φ.len * 2 ≤ q ^ φ.ell * q ^ φ.len * q := Nat.mul_le_mul_left _ hq
  have h8 : q ^ (b - R) = q ^ φ.ell * q ^ φ.len * q := by rw [hbR, pow_add, pow_add, pow_one]
  have e5 : q ^ φ.ell * (φ.u s + 1) = q ^ φ.ell * φ.u s + q ^ φ.ell := by ring
  have e6 : q ^ φ.ell * (c + 1) = q ^ φ.ell * c + q ^ φ.ell := by ring
  rw [h8]
  omega

theorem input_fst (hq : 2 ≤ q) {c k b R v : ℕ} (f s : Bool)
    (hlt : φ.lead c k (q ^ (b - R)) v s < q ^ b) :
    (φ.input hq c k b R v f s).1.val = φ.lead c k (q ^ (b - R)) v s :=
  Nat.mod_eq_of_lt hlt

theorem input_snd (hq : 2 ≤ q) {c k b R v : ℕ} (f s : Bool) (hinc : ∀ i, φ.inc f i < q ^ b) :
    (fun i => ((φ.input hq c k b R v f s).2 i).val) = φ.inc f := by
  funext i
  exact Nat.mod_eq_of_lt (hinc i)

/-- The leading input is below `q^b` when `v < q^R`. -/
theorem lead_lt (hq : 2 ≤ q) {c b R : ℕ} (hc : 1 ≤ c) (hb : φ.ell + φ.len + 1 + R = b)
    (hA : φ.A + c ≤ q ^ φ.ell) (hcl : c + 1 ≤ q ^ φ.len) {k v : ℕ} (hk : k < c)
    (hv : v < q ^ R) (s : Bool) : φ.lead c k (q ^ (b - R)) v s < q ^ b := by
  have hq0 : 0 < q := by omega
  have h := φ.lead_var_lt hq hc hb hA hcl hk s
  have hbq : q ^ b = q ^ R * q ^ (b - R) := by rw [← pow_add]; congr 1; omega
  have h2 : (v + 1) * q ^ (b - R) ≤ q ^ R * q ^ (b - R) := Nat.mul_le_mul_right _ hv
  unfold lead
  rw [hbq]
  have e : (v + 1) * q ^ (b - R) = v * q ^ (b - R) + q ^ (b - R) := by ring
  omega

end SlopeFamily

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- The hypotheses on the other label of one family: the top digits (choice of `v`), the window
below the cut (choice of `k`, test (2)) and the margin for the lower choices and carries. -/
structure SlopeOtherCut {a : ℕ} (φ : SlopeFamily q a) (c d k b v β ρ : ℕ)
    (carry : CubeVertex a → ℕ) : Prop where
  ell_ge : F'.word.length ≤ φ.ell
  total : φ.ell + φ.len + 1 + (F'.word.length + 1) = b
  top : (β / q ^ (b - (F'.word.length + 1)) + d * v) % q ^ (F'.word.length + 1) =
    lsdWordValue F'.word * q
  window : (β + d * φ.e₀ c k) % q ^ φ.ell =
    lsdWordValue F'.word * q ^ (φ.ell - F'.word.length) + ρ
  margin : ∀ f I, ρ + (d * ∑ i ∈ I, φ.inc f i + carry I) < q ^ (φ.ell - F'.word.length)
  hc : 1 ≤ c
  hdc : d ≤ c
  hA : φ.A + c ≤ q ^ φ.ell
  hcl : c + 1 ≤ q ^ φ.len
  hk : k < c

variable {F'}

theorem SlopeOtherCut.var_lt (hq : 2 ≤ q) {a : ℕ} {φ : SlopeFamily q a} {c d k b v β ρ : ℕ}
    {carry : CubeVertex a → ℕ} (h : F'.SlopeOtherCut φ c d k b v β ρ carry) (f s : Bool)
    (I : CubeVertex a) :
    d * φ.e₀ c k + (d * ∑ i ∈ I, φ.inc f i + carry I) + q ^ φ.ell * (d * (φ.u s / c)) <
      q ^ (b - (F'.word.length + 1)) := by
  apply φ.other_var_lt hq h.hc h.hdc h.total h.hA h.hcl h.hk s
  have h1 := h.margin f I
  have h2 : q ^ (φ.ell - F'.word.length) ≤ q ^ φ.ell := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Paper: b:two-slopes. The other label of a family choice: top digits, carry, value. -/
theorem SlopeOtherCut.split (hq : 2 ≤ q) {a : ℕ} {φ : SlopeFamily q a} {c d k b v β ρ : ℕ}
    {carry : CubeVertex a → ℕ} (h : F'.SlopeOtherCut φ c d k b v β ρ carry) (f s : Bool)
    (I : CubeVertex a) :
    let N := slopeTotal d (φ.lead c k (q ^ (b - (F'.word.length + 1))) v s) (φ.inc f) β (carry I) I
    N / q ^ b = (β + (d * v) * q ^ (b - (F'.word.length + 1))) / q ^ b ∧
    N % q ^ b = (β + (d * v) * q ^ (b - (F'.word.length + 1))) % q ^ b +
      (d * φ.e₀ c k + (d * ∑ i ∈ I, φ.inc f i + carry I) + q ^ φ.ell * (d * (φ.u s / c))) ∧
    N / q ^ (b - F'.word.length) % q ^ F'.word.length = lsdWordValue F'.word := by
  intro N
  have hN : N = β + (d * v) * q ^ (b - (F'.word.length + 1)) +
      (d * φ.e₀ c k + (d * ∑ i ∈ I, φ.inc f i + carry I) + q ^ φ.ell * (d * (φ.u s / c))) :=
    φ.other_total c d k _ v β s f (carry I) I
  rw [hN]
  have hlb : F'.word.length + 1 ≤ b := by have := h.total; omega
  exact split_other hq hlb β (d * v) (lsdWordValue F'.word) _ (lsdWordValue_lt hq F'.word) h.top
    (h.var_lt hq f s I)

/-- Paper: b:two-slopes. The other label leaves every family choice at the distinguished
image, since its top digits are the reset word. -/
theorem SlopeOtherCut.exit (hq : 2 ≤ q) {a : ℕ} {φ : SlopeFamily q a} {c d k b v β ρ : ℕ}
    {carry : CubeVertex a → ℕ} (h : F'.SlopeOtherCut φ c d k b v β ρ carry) (f s : Bool)
    (I : CubeVertex a) (U : Image (M := M')) :
    F'.act U (fixedLSDWord (q := q) (by omega) b
      (slopeTotal d (φ.lead c k (q ^ (b - (F'.word.length + 1))) v s) (φ.inc f) β (carry I) I)) =
      F'.baseImage := by
  have hlb : F'.word.length ≤ b := by have := h.total; omega
  rw [top_word hq F'.word hlb _ (h.split hq f s I).2.2, F'.act_append, F'.act_reset]

/-- Paper: b:two-slopes. Dividing the control quotient of the other label by its flat
counterpart cancels it completely (protected cut below `Z`, test (2)). -/
theorem SlopeOtherCut.flat_one (hq : 2 ≤ q) {a : ℕ} {φ : SlopeFamily q a} {c d k b v β ρ : ℕ}
    {carry : CubeVertex a → ℕ} (h : F'.SlopeOtherCut φ c d k b v β ρ carry)
    (incoming : CubeVertex a → Image (M := M')) :
    let W : Bool → Bool → CubeVertex a → List (Fin q) := fun f s I =>
      fixedLSDWord (q := q) (by omega) b
        (slopeTotal d (φ.lead c k (q ^ (b - (F'.word.length + 1))) v s) (φ.inc f) β (carry I) I)
    (F'.wordChoice incoming (W false true) * (F'.wordChoice incoming (W false false))⁻¹) *
      (F'.wordChoice incoming (W true true) * (F'.wordChoice incoming (W true false))⁻¹)⁻¹ = 1 := by
  intro W
  have hq0 : 0 < q := by omega
  have hle : F'.word.length ≤ φ.ell := h.ell_ge
  have hlb : F'.word.length + 1 ≤ b := by have := h.total; omega
  have hellb : φ.ell ≤ b - (F'.word.length + 1) := by have := h.total; omega
  let value : ℕ := (β + (d * v) * q ^ (b - (F'.word.length + 1))) % q ^ b + d * φ.e₀ c k
  have hcut : value % q ^ φ.ell = lsdWordValue F'.word * q ^ (φ.ell - F'.word.length) + ρ := by
    rw [← h.window]
    exact other_mod_cut hq0 hellb hlb β (d * v) (d * φ.e₀ c k)
  have hρ : ρ < q ^ (φ.ell - F'.word.length) := by
    have := h.margin false ∅
    omega
  have hdig := window_digits hq0 hle value (lsdWordValue F'.word) ρ hcut hρ
    (lsdWordValue_lt hq F'.word)
  have hZ : q ^ φ.ell = q ^ (φ.ell - F'.word.length) * q ^ F'.word.length := by rw [← pow_add]; congr 1; omega
  have hgood : ¬ AvoidsReset F'.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ (φ.ell - F'.word.length)) (q ^ F'.word.length) (Nat.pow_pos (by omega)) value)) := by
    have hseg : integerSegment (q ^ (φ.ell - F'.word.length)) (q ^ F'.word.length) (Nat.pow_pos (by omega)) value =
        ⟨lsdWordValue F'.word, lsdWordValue_lt hq F'.word⟩ := Fin.ext hdig.2
    rw [hseg, digitBlock_of_value hq F'.word]
    exact not_avoidsReset_self _
  have key := F'.protected_choices_flat_one (I := CubeVertex a) (C := Bool × Bool) hq ∅ incoming
    (fun p I => W p.1 p.2 I) (fun f s => (f, s)) (φ.ell - F'.word.length) F'.word.length b value
    (fun f I => d * ∑ i ∈ I, φ.inc f i + carry I) (fun s => d * (φ.u s / c))
    (by omega) (fun f s I => by simp only [W, fixedLSDWord_length])
    (fun f s I => by
      simp only [W]
      rw [fixedLSDWord_value, (h.split hq f s I).2.1, ← pow_add, show φ.ell - F'.word.length + F'.word.length = φ.ell by omega]
      ring)
    (fun f I => by
      have := h.margin f I
      rw [hdig.1]
      exact this)
    hgood
  exact key

end ResetFrame

end

end GelfondSarnak.Automata
