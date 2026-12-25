import GelfondSarnak.Morphic.OAIListEnc
import GelfondSarnak.Morphic.OAIPrimitive
import GelfondSarnak.Morphic.OAIGapClass
import GelfondSarnak.Morphic.OAIUnlitClass

/-!
# Constraints from private primes (OAI Lemma 15.2)

OAI, Lemma 15.2 (Constraints from private primes): "Let `d` be a numerical closed line, and let
`F` contain its core prime labels and all labels occurring at least twice on the line. Suppose
`t₀` primitive specifications attached at line vertices qualify simultaneously. Suppose that each
has a prime outside `F` absent from every other specification in this family. For sufficiently
large `B`, their numerical labels satisfy a triangular system on at least `B^{2ε}` distinct
selected prime variables of the kind in Lemma 13.7. Each constraint uses one intrinsic suffix
displacement, or the difference of two witness prefixes and a line segment. Its nonzero
expressions have logarithmic size `O(B log B)` even when numerical label-size restrictions are
dropped."

OAI, proof of Lemma 15.2: "Order the witnesses by nondecreasing attachment indices
`k₁, …, k_{t₀}`; break ties arbitrarily. For witness `j`, choose a private prime `q_j ∉ F`, write
`p_j` for its extra prime, and choose a tail prime `r_j` as in Lemma 13.5. Thus `r_j` occurs only
in its final constant block. That lemma supplies two coefficient facts:
(i) the intrinsic suffix displacement divisible by `p_j` is linear in a tail-only prime, with
coefficient nonzero modulo `p_j`;
(ii) if a prime occurs before the constant tail, its coefficient in the prefix displacement
immediately preceding that tail is nonzero modulo `r_j`.
All private primes `q_j` are distinct. Each occurs at most once as a label on the original line,
because it is outside `F`. We divide into three cases to control every dependence on another
selected variable.

*Private primes in intrinsic suffix constraints.* Suppose at least `t₀/10` witnesses have
`q_j = p_j` or have `q_j` occurring only in the constant tail. In the first situation `q_j`
divides the intrinsic suffix displacement, which is nonzero by simplicity and does not involve
`q_j`. In the second situation use that suffix constraint as a linear congruence in `q_j` modulo
`p_j`; its coefficient is nonzero by (i). The private-prime property excludes every other
selected `q` from the witness, including from its modulus. These constraints have no
dependencies on the other selected variables and hence form a triangular system.

*Tail primes first or last appearing among the witnesses.* Suppose at least `t₀/10` witnesses
have `r_j` absent from every earlier witness. Select these tail primes in increasing witness
order. They are distinct: equality between two would make the latter prime occur in an earlier
witness. Use the intrinsic suffix congruence for each selected `r_j`. No later selected tail prime
occurs in this witness, by its defining absence property. This also excludes later selected
variables from the modulus `p_j`. Thus each constraint uses only its own variable, earlier
selected variables, and nonselected variables, and its coefficient is nonzero modulo `p_j` by
(i). If instead at least `t₀/10` witnesses have `r_j` absent from every later witness, the same
argument in decreasing witness order applies.

*Comparing two activities of a shared tail prime.* If none of these cases applies, fewer than
`3t₀/10` witnesses have been excluded by their three respective conditions. Retain at least
`t₀/2` witnesses for which `q_j` occurs before the tail and `r_j` appears in both an earlier and a
later witness. Since `q_j` occurs at most once on the original line, it is absent either from all
steps `1, …, k_j` or from all steps `k_j + 1, …, ℓ`. At least `t₀/4` of the retained witnesses
satisfy the same one of these two absence conditions.

First consider the family absent from steps `1, …, k_j`, ordered increasingly by attachment
index. For its witness `j`, choose an earlier witness `i = i(j)` using `r_j`. In witness `i`,
choose a vertex at which `r_j` is active: its starting vertex if `r_j` is its extra prime, or the
origin of an edge carrying `r_j` otherwise. Let `T_i` be this vertex's offset relative to that
witness's start. Let `P_j` be the prefix displacement of witness `j` immediately preceding its
constant tail. Joint qualification implies

`b_{k_j} − b_{k_i} + P_j − T_i ≡ 0 (mod r_j)`.   (15.7)

The coefficient of `q_j` in this congruence is exactly its coefficient in `P_j`: privateness
excludes it from witness `i`, and the selected absence condition excludes it from the line
segment between `k_i` and `k_j`. This coefficient is nonzero modulo `r_j` by (ii).

Now take a later selected private variable `q_s`. It occurs in neither witness `i` nor witness
`j`, by privateness. Moreover `k_s ≥ k_j`, and its own absence condition excludes it from every
line step through `k_s`, hence from the segment in (15.7). Thus no later selected variable occurs
in that congruence. The modulus `r_j` is not any selected private prime: it differs from `q_j`
because `q_j` occurs before the tail, and it differs from all other `q_s` by privateness. This
proves triangularity in increasing order. Equal attachment indices merely make the corresponding
line segment empty.

For the family absent from steps after `k_j`, order the witnesses decreasingly and compare
witness `j` to a later witness containing `r_j`. Equation (15.7) has the same form, now with its
line segment after `k_j`. A later selected variable in this decreasing order has attachment
`k_s ≤ k_j` and is absent from all steps after `k_s`, so it is absent from that segment.
Privateness excludes it from the two witness prefixes. Fact (ii) again supplies the nonzero
coefficient. This gives a triangular system in decreasing order. The attained comparison
displacement may equal zero; that causes no difficulty, since we use an invertible linear
congruence, not a divisibility constraint with the selected prime as modulus.

Every case provides at least `t₀/20` selected variables for sufficiently large `B`, allowing for
integer parts. This is greater than `B^{2ε}`. Each label is a squarefree product of at most `J`
primes at most `e^B`, so its logarithm is at most `BJ = O(B log B)` even without the divisor-bin
restrictions. A suffix or a comparison above uses `O(ℓ + L)` such terms. Every nonzero expression
consequently has logarithmic size `O(B log B)`. The constraint choices are specified by witness
and line positions and prime slots, within the enumeration allowed in Lemma 13.7. All its
hypotheses are now verified."

## Lean form

* `ErrCls h B ε e L`: the specifications of the list `L` qualify jointly at a common `x`, and `L`
  contains `t₀ = oaiT0 B` private witnesses (`PrivWit`, relative to `F = fixedSet`).
* Lists are encoded by `listStruct` / `listTuple` (OAIListEnc): line step `t` is the coordinate
  `lineSlot t`, label step `t` of entry `i` the coordinate `specSlot i t`.
* A test is described by a code (`PrivCode`): its type (`dvdTest` when `q_j = p_j`, `linTest`
  otherwise), the selected and modulus prime coordinates, and its step set (`privSteps`): an
  oriented line segment between two vertices, the forward label steps `[a₁, b₁)` of one entry
  and the backward label steps `[0, b₂)` of another. An intrinsic suffix displacement is the
  forward segment `[i₀, m)` of the witness alone; the comparison (15.7) is the line segment
  `k_i → k_j`, the forward prefix `[0, tailStart)` of witness `j` and the backward prefix
  `[0, T_i)` of witness `i`.
* A description is `δ : Fin K → PrivCode`, test `j` being given by `δ (j mod K)` (`privTests`);
  the description set `Δ` keeps exactly the descriptions whose tests are triangular, so its size
  is at most `privDmax = privBase ^ K ≤ exp((C₀ + 20) B log² B)` (`priv_Dmax_le`).
* Sizes: every label is at most `e^{BJ}`, so with `N = ℓ + 2t₀(L + 1)` (`privN`) every nonzero
  expression has absolute value at most `2 N h e^{BJ}`, and
  `M = log(2 N h e^{BJ} + 1) ≤ (C₀ + 20) B log B` (`privM`, `priv_M_le`).

Deviation in the bookkeeping (not in the mathematics): instead of the three cases with
thresholds `t₀/10`, `t₀/10`, `t₀/4`, the witnesses are covered by five classes
(`clsA`; `clsB dir` and `clsC dir` for the increasing order `dir = true` and the decreasing order
`dir = false`, both encoded by `key`), and pigeonhole gives one class with at least
`K = ⌊t₀/5⌋` (`privK`) members; for large `B` this exceeds `B^{2ε}`. The main statement is
`priv_class_data`, with `C = C₀ + 20`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### The class -/

/-- The error class of OAI Proposition 15.3. -/
def ErrCls (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (L : Finset (ℕ × PathSpec)) : Prop :=
  (∃ x : ℤ, ∀ c ∈ L, c.2.Qual h (x + pathOff h (extSgn ε) (extLab e) c.1)) ∧
    ∃ W ⊆ L, W.card = oaiT0 B ∧ PrivWit (fixedSet B n (extLab e)) W

/-- The number of selected variables: `⌊t₀/5⌋`. -/
def privK (B : ℝ) : ℕ := oaiT0 B / 5

/-! ### Step sets and test codes -/

section steps

variable (n k Lmax : ℕ)

/-- The line steps between the vertices `u` and `v`, oriented from `u` to `v`. -/
def privLine (u v : ℕ) : Finset (Fin (n + k * (Lmax + 1)) × Bool) :=
  ((Finset.univ : Finset (Fin n)).filter fun t : Fin n =>
      min u v ≤ (t : ℕ) ∧ (t : ℕ) < max u v).image
    fun t => (lineSlot n k Lmax t, decide (u ≤ v))

/-- The label steps `[a, b)` of entry `i`, with orientation `o`. -/
def privSpec (i : Fin k) (a b : ℕ) (o : Bool) : Finset (Fin (n + k * (Lmax + 1)) × Bool) :=
  ((Finset.univ : Finset (Fin Lmax)).filter fun t : Fin Lmax => a ≤ (t : ℕ) ∧ (t : ℕ) < b).image
    fun t => (specSlot n k Lmax i t.castSucc, o)

/-- The steps of a test: the line segment from `u` to `v`, the forward label steps `[a₁, b₁)` of
entry `i₁` and the backward prefix `[0, b₂)` of entry `i₂`. -/
def privSteps (u v : ℕ) (i₁ : Fin k) (a₁ b₁ : ℕ) (i₂ : Fin k) (b₂ : ℕ) :
    Finset (Fin (n + k * (Lmax + 1)) × Bool) :=
  privLine n k Lmax u v ∪ privSpec n k Lmax i₁ a₁ b₁ true ∪ privSpec n k Lmax i₂ 0 b₂ false

/-- Test codes: the type, the selected and modulus coordinates, the line segment `(u, v)`, the
entry segment `(i₁, a₁, b₁)` and the entry prefix `(i₂, b₂)`. -/
abbrev PrivCode (r : ℕ) :=
  Bool × Fin r × Fin r × Fin (n + 1) × Fin (n + 1) × Fin k × Fin (Lmax + 1) × Fin (Lmax + 1) ×
    Fin k × Fin (Lmax + 1)

/-- The steps described by a code. -/
def pcSteps {r : ℕ} (c : PrivCode n k Lmax r) : Finset (Fin (n + k * (Lmax + 1)) × Bool) :=
  privSteps n k Lmax c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1
    c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2

/-- The test described by a code: type 1 (`dvdTest`) or type 2 (`linTest`), with `K₀ = 0`. -/
def pcTest (h : ℕ) {r : ℕ} (εs : Fin (n + k * (Lmax + 1)) → Bool)
    (s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)) (c : PrivCode n k Lmax r) : OAITest r :=
  if c.1 then dvdTest h εs s (pcSteps n k Lmax c) 0 c.2.1
  else linTest h εs s (pcSteps n k Lmax c) 0 c.2.1 c.2.2.1

/-- The tests of a description `δ`: test `j` is described by `δ (j mod K)`. -/
def privTests (h : ℕ) {r : ℕ} (εs : Fin (n + k * (Lmax + 1)) → Bool)
    (s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)) (K : ℕ) (hK : 0 < K)
    (δ : Fin K → PrivCode n k Lmax r) (j : ℕ) : OAITest r :=
  pcTest n k Lmax h εs s (δ (gapIdx K hK j))

/-- Clamping into `Fin (m + 1)`. -/
def privFin (m a : ℕ) : Fin (m + 1) := ⟨min a m, by omega⟩

theorem privFin_val {m a : ℕ} (ha : a ≤ m) : (privFin m a : ℕ) = a := by
  simp [privFin, ha]

/-- A code from its entries. -/
def mkCode {r : ℕ} (t : Bool) (sel modc : Fin r) (u v : ℕ) (i₁ : Fin k) (a₁ b₁ : ℕ) (i₂ : Fin k)
    (b₂ : ℕ) : PrivCode n k Lmax r :=
  (t, sel, modc, privFin n u, privFin n v, i₁, privFin Lmax a₁, privFin Lmax b₁, i₂,
    privFin Lmax b₂)

theorem pcSteps_mkCode {r : ℕ} (t : Bool) (sel modc : Fin r) {u v : ℕ} (i₁ : Fin k)
    {a₁ b₁ : ℕ} (i₂ : Fin k) {b₂ : ℕ} (hu : u ≤ n) (hv : v ≤ n) (ha₁ : a₁ ≤ Lmax)
    (hb₁ : b₁ ≤ Lmax) (hb₂ : b₂ ≤ Lmax) :
    pcSteps n k Lmax (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂) =
      privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂ := by
  simp only [pcSteps, mkCode, privFin_val hu, privFin_val hv, privFin_val ha₁, privFin_val hb₁,
    privFin_val hb₂]

end steps

/-! ### Encoded lines with lists -/

/-- An encoded line with a list: slot labels `g`, step signs `εs`, a shape `s` and prime values
`f` decoding `g`, the line signs and labels, and the entries `σ`, related as in `listTuple`. -/
structure PrivEnc (n k Lmax r : ℕ) where
  /-- The line signs -/
  sg : ℕ → Bool
  /-- The line labels -/
  lab : ℕ → ℕ
  /-- The entries -/
  σ : Fin k → PathSpec
  /-- The step signs of the slots -/
  εs : Fin (n + k * (Lmax + 1)) → Bool
  /-- The shape -/
  s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)
  /-- The prime values -/
  f : Fin r → ℕ
  /-- The slot labels -/
  g : Fin (n + k * (Lmax + 1)) → ℕ
  dec : ∀ u, ∏ j ∈ s u, f j = g u
  shape : ∀ u j, j ∈ s u ↔ f j ∈ (g u).primeFactors
  g_line : ∀ t : Fin n, g (lineSlot n k Lmax t) = lab t
  ε_line : ∀ t : Fin n, εs (lineSlot n k Lmax t) = sg t
  g_spec : ∀ (i : Fin k) (t : Fin Lmax),
    g (specSlot n k Lmax i t.castSucc) = if (t : ℕ) < (σ i).m then (σ i).lab t else 1
  ε_spec : ∀ (i : Fin k) (t : Fin Lmax), εs (specSlot n k Lmax i t.castSucc) = (σ i).sgn t

/-- `∑_{t : Fin M, a ≤ t < b} G t = ∑_{t ∈ [a, b)} G t` for `b ≤ M`. -/
theorem priv_sum_fin {M : ℕ} (G : ℕ → ℤ) {a b : ℕ} (hb : b ≤ M) :
    ∑ t ∈ (Finset.univ : Finset (Fin M)).filter (fun t : Fin M => a ≤ (t : ℕ) ∧ (t : ℕ) < b), G t =
      ∑ t ∈ Finset.Ico a b, G t := by
  have hmap : ((Finset.univ : Finset (Fin M)).filter
      (fun t : Fin M => a ≤ (t : ℕ) ∧ (t : ℕ) < b)).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← hmap, Finset.sum_map]
  rfl

/-- `b_j − b_i = ∑_{i ≤ t < j} ε_t h e_t`. -/
theorem priv_pathOff_sub (h : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    pathOff h sg lab j - pathOff h sg lab i =
      ∑ t ∈ Finset.Ico i j, oaiSgn (sg t) * (h : ℤ) * (lab t : ℤ) := by
  unfold pathOff
  rw [Finset.sum_Ico_eq_sub _ hij]

theorem priv_lineSlot_inj {n k Lmax : ℕ} : Function.Injective (lineSlot n k Lmax) := by
  intro a b hab
  have := congrArg Fin.val hab
  simp only [lineSlot] at this
  exact Fin.ext this

theorem priv_specSlot_val {n k Lmax : ℕ} (i : Fin k) (t : Fin (Lmax + 1)) :
    (specSlot n k Lmax i t : ℕ) = n + (i : ℕ) * (Lmax + 1) + t := rfl

theorem priv_specSlot_inj {n k Lmax : ℕ} (i : Fin k) :
    Function.Injective fun t : Fin Lmax => specSlot n k Lmax i t.castSucc := by
  intro a b hab
  have := congrArg Fin.val hab
  simp only [priv_specSlot_val, Fin.val_castSucc] at this
  exact Fin.ext (by omega)

theorem priv_line_disj_spec (n k Lmax : ℕ) (u v : ℕ) (i : Fin k) (a b : ℕ) (o : Bool) :
    Disjoint (privLine n k Lmax u v) (privSpec n k Lmax i a b o) := by
  rw [Finset.disjoint_left]
  intro io h1 h2
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨t', -, ht'⟩ := Finset.mem_image.1 h2
  have := congrArg (fun z => ((z.1 : Fin _) : ℕ)) ht'
  simp only [priv_specSlot_val, lineSlot] at this
  have := t.2
  omega

theorem priv_spec_disj (n k Lmax : ℕ) (i : Fin k) (a b : ℕ) (i' : Fin k) (a' b' : ℕ) :
    Disjoint (privSpec n k Lmax i a b true) (privSpec n k Lmax i' a' b' false) := by
  rw [Finset.disjoint_left]
  intro io h1 h2
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨t', -, ht'⟩ := Finset.mem_image.1 h2
  have := congrArg Prod.snd ht'
  simp at this

namespace PrivEnc

variable {n k Lmax r : ℕ} (E : PrivEnc n k Lmax r) (h : ℕ)

theorem prod_cast (u : Fin (n + k * (Lmax + 1))) :
    ∏ j ∈ E.s u, ((E.f j : ℕ) : ℤ) = (E.g u : ℤ) := by
  rw [← E.dec u, Nat.cast_prod]

theorem stepTerm_eq (io : Fin (n + k * (Lmax + 1)) × Bool) :
    stepTerm h E.εs E.s E.f io =
      (if io.2 then 1 else -1) * oaiSgn (E.εs io.1) * h * (E.g io.1 : ℤ) := by
  unfold stepTerm
  rw [E.prod_cast]

theorem stepTerm_line (t : Fin n) (o : Bool) :
    stepTerm h E.εs E.s E.f (lineSlot n k Lmax t, o) =
      (if o then 1 else -1) * (oaiSgn (E.sg t) * h * (E.lab t : ℤ)) := by
  rw [E.stepTerm_eq]
  simp only
  rw [E.g_line, E.ε_line]
  ring

theorem stepTerm_spec (i : Fin k) (t : Fin Lmax) (ht : (t : ℕ) < (E.σ i).m) (o : Bool) :
    stepTerm h E.εs E.s E.f (specSlot n k Lmax i t.castSucc, o) =
      (if o then 1 else -1) * (oaiSgn ((E.σ i).sgn t) * h * ((E.σ i).lab t : ℤ)) := by
  rw [E.stepTerm_eq]
  simp only
  rw [E.g_spec, if_pos ht, E.ε_spec]
  ring

/-- The displacement along the line steps from `u` to `v` is `b_v − b_u`. -/
theorem sum_line {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    ∑ io ∈ privLine n k Lmax u v, stepTerm h E.εs E.s E.f io =
      pathOff h E.sg E.lab v - pathOff h E.sg E.lab u := by
  unfold privLine
  rw [Finset.sum_image (fun a _ b _ hab => priv_lineSlot_inj (congrArg Prod.fst hab))]
  simp only [E.stepTerm_line]
  rw [priv_sum_fin (fun t => (if decide (u ≤ v) then 1 else -1) *
    (oaiSgn (E.sg t) * h * (E.lab t : ℤ))) (max_le hu hv), ← Finset.mul_sum]
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv, ← priv_pathOff_sub h E.sg E.lab huv]
    simp only [huv, decide_true, ↓reduceIte, one_mul]
  · rw [min_eq_right huv, max_eq_left huv, ← priv_pathOff_sub h E.sg E.lab huv]
    rcases Nat.eq_or_lt_of_le huv with heq | hlt
    · rw [heq]; ring
    · have : ¬ u ≤ v := by omega
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
      ring

/-- The displacement along the label steps `[a, b)` of entry `i`. -/
theorem sum_spec (i : Fin k) {a b : ℕ} (o : Bool) (hab : a ≤ b) (hb : b ≤ (E.σ i).m)
    (hm : (E.σ i).m ≤ Lmax) :
    ∑ io ∈ privSpec n k Lmax i a b o, stepTerm h E.εs E.s E.f io =
      (if o then 1 else -1) * ((E.σ i).off h b - (E.σ i).off h a) := by
  unfold privSpec
  rw [Finset.sum_image (fun a _ b _ hab => priv_specSlot_inj i (congrArg Prod.fst hab))]
  rw [Finset.sum_congr rfl fun t ht => E.stepTerm_spec h i t
    (by have := (Finset.mem_filter.1 ht).2.2; omega) o]
  rw [priv_sum_fin (fun t => (if o then 1 else -1) *
    (oaiSgn ((E.σ i).sgn t) * h * ((E.σ i).lab t : ℤ))) (hb.trans hm), ← Finset.mul_sum,
    PathSpec.off_sub_eq_sum h (E.σ i) hab]

/-- The displacement along the steps of a test. -/
theorem stepDisp_steps {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) (i₁ : Fin k) {a₁ b₁ : ℕ}
    (i₂ : Fin k) {b₂ : ℕ} (hab : a₁ ≤ b₁) (hb₁ : b₁ ≤ (E.σ i₁).m) (hm₁ : (E.σ i₁).m ≤ Lmax)
    (hb₂ : b₂ ≤ (E.σ i₂).m) (hm₂ : (E.σ i₂).m ≤ Lmax) :
    stepDisp h E.εs E.s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) E.f =
      (pathOff h E.sg E.lab v - pathOff h E.sg E.lab u) +
        ((E.σ i₁).off h b₁ - (E.σ i₁).off h a₁) - (E.σ i₂).off h b₂ := by
  unfold stepDisp privSteps
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨priv_line_disj_spec n k Lmax u v i₂ 0 b₂
    false, priv_spec_disj n k Lmax i₁ a₁ b₁ i₂ 0 b₂⟩),
    Finset.sum_union (priv_line_disj_spec n k Lmax u v i₁ a₁ b₁ true), E.sum_line h hu hv,
    E.sum_spec h i₁ true hab hb₁ hm₁, E.sum_spec h i₂ false (Nat.zero_le _) hb₂ hm₂]
  simp only [↓reduceIte, Bool.false_eq_true, PathSpec.off_zero]
  ring

/-- A coordinate absent from the labels of all steps of a test is not used by them. -/
theorem not_mem_stepCoords (j : Fin r) {u v : ℕ} (i₁ : Fin k) {a₁ b₁ : ℕ} (i₂ : Fin k) {b₂ : ℕ}
    (hb₁ : b₁ ≤ (E.σ i₁).m) (hb₂ : b₂ ≤ (E.σ i₂).m)
    (hl : ∀ t < n, min u v ≤ t → t < max u v → E.f j ∉ (E.lab t).primeFactors)
    (h1 : ∀ t, a₁ ≤ t → t < b₁ → E.f j ∉ ((E.σ i₁).lab t).primeFactors)
    (h2 : ∀ t < b₂, E.f j ∉ ((E.σ i₂).lab t).primeFactors) :
    j ∉ stepCoords E.s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) := by
  intro hj
  obtain ⟨io, hio, hjs⟩ := Finset.mem_biUnion.1 hj
  rw [E.shape] at hjs
  unfold privSteps at hio
  rcases Finset.mem_union.1 hio with hio | hio
  · rcases Finset.mem_union.1 hio with hio | hio
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hio
      have ht' := (Finset.mem_filter.1 ht).2
      rw [E.g_line] at hjs
      exact hl t t.2 ht'.1 ht'.2 hjs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hio
      have ht' := (Finset.mem_filter.1 ht).2
      rw [E.g_spec, if_pos (by omega)] at hjs
      exact h1 t ht'.1 ht'.2 hjs
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hio
    have ht' := (Finset.mem_filter.1 ht).2
    rw [E.g_spec, if_pos (by omega)] at hjs
    exact h2 t ht'.2 hjs

theorem prod_erase (u : Fin (n + k * (Lmax + 1))) {j : Fin r} (hj : j ∈ E.s u)
    (hf : 0 < E.f j) :
    ∏ i ∈ (E.s u).erase j, ((E.f i : ℕ) : ℤ) = ((E.g u / E.f j : ℕ) : ℤ) := by
  have h1 := Finset.mul_prod_erase (E.s u) E.f hj
  rw [E.dec] at h1
  rw [← Nat.cast_prod, ← h1, Nat.mul_div_cancel_left _ hf]

/-- The coefficient of a type 2 test whose selected prime occurs only on the entry segment
`[a₁, b₁)` of entry `i₁` is its coefficient `coefIn` there. -/
theorem linTest_a (sel modc : Fin r) {u v : ℕ} (i₁ : Fin k) {a₁ b₁ : ℕ} (i₂ : Fin k) {b₂ : ℕ}
    (hb₁ : b₁ ≤ (E.σ i₁).m) (hm₁ : (E.σ i₁).m ≤ Lmax) (hb₂ : b₂ ≤ (E.σ i₂).m)
    (hq : (E.f sel).Prime)
    (hlab0 : ∀ t < (E.σ i₁).m, (E.σ i₁).lab t ≠ 0)
    (hl : ∀ t < n, min u v ≤ t → t < max u v → E.f sel ∉ (E.lab t).primeFactors)
    (h2 : ∀ t < b₂, E.f sel ∉ ((E.σ i₂).lab t).primeFactors) :
    (linTest h E.εs E.s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) 0 sel modc).a E.f =
      PathSpec.coefIn h (E.σ i₁) (E.f sel) (Finset.Ico a₁ b₁) := by
  simp only [linTest]
  rw [Finset.sum_filter]
  unfold privSteps
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨priv_line_disj_spec n k Lmax u v i₂ 0 b₂
    false, priv_spec_disj n k Lmax i₁ a₁ b₁ i₂ 0 b₂⟩),
    Finset.sum_union (priv_line_disj_spec n k Lmax u v i₁ a₁ b₁ true)]
  have e1 : ∑ io ∈ privLine n k Lmax u v, (if sel ∈ E.s io.1 then (if io.2 then 1 else -1) *
      oaiSgn (E.εs io.1) * (h : ℤ) * ∏ j ∈ (E.s io.1).erase sel, ((E.f j : ℕ) : ℤ) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun io hio => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hio
    have ht' := (Finset.mem_filter.1 ht).2
    rw [if_neg]
    rw [E.shape, E.g_line]
    exact hl t t.2 ht'.1 ht'.2
  have e3 : ∑ io ∈ privSpec n k Lmax i₂ 0 b₂ false, (if sel ∈ E.s io.1 then
      (if io.2 then 1 else -1) * oaiSgn (E.εs io.1) * (h : ℤ) *
        ∏ j ∈ (E.s io.1).erase sel, ((E.f j : ℕ) : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun io hio => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hio
    have ht' := (Finset.mem_filter.1 ht).2
    rw [if_neg]
    rw [E.shape, E.g_spec, if_pos (by omega)]
    exact h2 t ht'.2
  rw [e1, e3, zero_add, add_zero]
  unfold privSpec
  rw [Finset.sum_image (fun a _ b _ hab => priv_specSlot_inj i₁ (congrArg Prod.fst hab))]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin Lmax)).filter
      (fun t : Fin Lmax => a₁ ≤ (t : ℕ) ∧ (t : ℕ) < b₁),
      (if sel ∈ E.s (specSlot n k Lmax i₁ t.castSucc) then (if true = true then 1 else -1) *
        oaiSgn (E.εs (specSlot n k Lmax i₁ t.castSucc)) * (h : ℤ) *
          ∏ j ∈ (E.s (specSlot n k Lmax i₁ t.castSucc)).erase sel, ((E.f j : ℕ) : ℤ) else 0) =
      (fun t : ℕ => if E.f sel ∣ (E.σ i₁).lab t then oaiSgn ((E.σ i₁).sgn t) * (h : ℤ) *
        (((E.σ i₁).lab t / E.f sel : ℕ) : ℤ) else 0) t := by
    intro t ht
    have ht' := (Finset.mem_filter.1 ht).2
    have htm : (t : ℕ) < (E.σ i₁).m := by omega
    have hg := E.g_spec i₁ t
    rw [if_pos htm] at hg
    have hiff : sel ∈ E.s (specSlot n k Lmax i₁ t.castSucc) ↔ E.f sel ∣ (E.σ i₁).lab t := by
      rw [E.shape, hg, Nat.mem_primeFactors]
      exact ⟨fun h => h.2.1, fun h => ⟨hq, h, hlab0 t htm⟩⟩
    by_cases hd : E.f sel ∣ (E.σ i₁).lab t
    · have hmem := hiff.2 hd
      simp only [hmem, hd, ↓reduceIte]
      rw [E.prod_erase _ hmem hq.pos, hg, E.ε_spec]
      ring
    · have hmem : sel ∉ E.s (specSlot n k Lmax i₁ t.castSucc) := fun h => hd (hiff.1 h)
      simp only [hmem, hd, ↓reduceIte]
  refine (Finset.sum_congr rfl hterm).trans ?_
  refine (priv_sum_fin (fun t : ℕ => if E.f sel ∣ (E.σ i₁).lab t then
    oaiSgn ((E.σ i₁).sgn t) * (h : ℤ) * (((E.σ i₁).lab t / E.f sel : ℕ) : ℤ) else 0)
    (hb₁.trans hm₁)).trans ?_
  unfold PathSpec.coefIn
  rw [Finset.sum_filter]

end PrivEnc

/-! ### Assembly of a triangular family -/

theorem priv_not_mem_testCoords {ℓ r : ℕ} {s : Fin ℓ → Finset (Fin r)}
    {P : Finset (Fin ℓ × Bool)} {sel modc j : Fin r} (h1 : j ≠ sel) (h2 : j ≠ modc)
    (h3 : j ∉ stepCoords s P) : j ∉ testCoords s P sel modc := by
  intro hj
  rcases Finset.mem_insert.1 hj with h | hj
  · exact h1 h
  rcases Finset.mem_insert.1 hj with h | hj
  · exact h2 h
  · exact h3 hj

/-- Admissibility is monotone in the logarithmic size. -/
theorem priv_good_mono {r : ℕ} {t : OAITest r} {B M M' : ℝ} (ht : t.Good B M) (hMM : M ≤ M') :
    t.Good B M' :=
  ⟨ht.modc_ne, ht.Z_upd, ht.a_upd, ht.c_upd, fun f hf hZ => (ht.logZ f hf hZ).trans hMM⟩

theorem priv_log_le {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : 1 ≤ c) :
    Real.log a ≤ Real.log c := by
  rcases ha.lt_or_eq with ha | ha
  · exact Real.log_le_log ha hac
  · rw [← ha, Real.log_zero]; exact Real.log_nonneg hc

/-- The logarithmic size `log(2N h e^{BJ} + 1)` of the tests. -/
def privM (N h J : ℕ) (B : ℝ) : ℝ := Real.log (2 * N * h * Real.exp B ^ J + 1)

section assemble

variable {n k Lmax r : ℕ} (h : ℕ) (εs : Fin (n + k * (Lmax + 1)) → Bool)
  (s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)) (f : Fin r → ℕ)

theorem pcTest_sel (c : PrivCode n k Lmax r) : (pcTest n k Lmax h εs s c).sel = c.2.1 := by
  unfold pcTest; split_ifs <;> rfl

/-- A family of codes whose tests hold, whose type 2 tests have a modulus different from the
selected coordinate, and in which no later selected coordinate is used by an earlier test. -/
def PrivFam {K : ℕ} (δ : Fin K → PrivCode n k Lmax r) : Prop :=
  (∀ a, (pcTest n k Lmax h εs s (δ a)).Holds f) ∧
    (∀ a, (δ a).1 = false → (δ a).2.2.1 ≠ (δ a).2.1) ∧
    ∀ a b : Fin K, a < b →
      (δ b).2.1 ∉ testCoords s (pcSteps n k Lmax (δ a)) (δ a).2.1 (δ a).2.2.1

theorem pcTest_holds_dvd (c : PrivCode n k Lmax r) (hc : c.1 = true)
    (hsel : c.2.1 ∉ stepCoords s (pcSteps n k Lmax c))
    (hne : stepDisp h εs s (pcSteps n k Lmax c) f ≠ 0)
    (hdvd : ((f c.2.1 : ℕ) : ℤ) ∣ stepDisp h εs s (pcSteps n k Lmax c) f) :
    (pcTest n k Lmax h εs s c).Holds f := by
  unfold pcTest
  rw [if_pos hc]
  unfold OAITest.Holds
  simp only [dvdTest, ↓reduceIte]
  have hZ' := dvdTest_Z h εs s (pcSteps n k Lmax c) 0 _ hsel f
  simp only [dvdTest] at hZ'
  rw [hZ', zero_add]
  exact ⟨hne, hdvd⟩

theorem pcTest_holds_lin (c : PrivCode n k Lmax r) (hc : c.1 = false)
    (ha : ¬ ((f c.2.2.1 : ℕ) : ℤ) ∣ (linTest h εs s (pcSteps n k Lmax c) 0 c.2.1 c.2.2.1).a f)
    (hd : ((f c.2.2.1 : ℕ) : ℤ) ∣ stepDisp h εs s (pcSteps n k Lmax c) f) :
    (pcTest n k Lmax h εs s c).Holds f := by
  unfold pcTest
  rw [if_neg (by simp [hc])]
  exact gap_linTest_holds h εs s _ _ _ f ha hd

/-- A family of codes as in `PrivFam` describes a triangular family of admissible tests that
holds. -/
theorem priv_assemble {B : ℝ} (hB0 : 0 ≤ B) {J : ℕ} (hsJ : ∀ u, (s u).card ≤ J) {K : ℕ}
    (hK : 0 < K) (δ : Fin K → PrivCode n k Lmax r) (hδ : PrivFam h εs s f δ) :
    OAITest.Triangular (privTests n k Lmax h εs s K hK δ) K B
        (privM (n + k * (Lmax + 1)) h J B) ∧
      ∀ j, (privTests n k Lmax h εs s K hK δ j).Holds f := by
  obtain ⟨hholds, hmod, hlater⟩ := hδ
  refine ⟨?_, fun j => hholds _⟩
  refine triangular_of_coords _ K (fun j => testCoords s (pcSteps n k Lmax (δ (gapIdx K hK j)))
    (δ (gapIdx K hK j)).2.1 (δ (gapIdx K hK j)).2.2.1) ?_ ?_ ?_ ?_
  · intro j _ f₁ f₂ hfg
    show (pcTest n k Lmax h εs s (δ (gapIdx K hK j))).Holds f₁ ↔
      (pcTest n k Lmax h εs s (δ (gapIdx K hK j))).Holds f₂
    unfold pcTest
    split_ifs
    · refine dvdTest_congr h εs s _ 0 _ fun i hi => hfg i ?_
      rcases Finset.mem_insert.1 hi with h1 | h1
      · exact Finset.mem_insert.2 (Or.inl h1)
      rcases Finset.mem_insert.1 h1 with h2 | h2
      · exact Finset.mem_insert.2 (Or.inl h2)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)
    · exact linTest_congr h εs s _ 0 _ _ hfg
  · intro l hl l' hl' hll'
    simp only [privTests, pcTest_sel] at hll'
    have key : gapIdx K hK l = gapIdx K hK l' := by
      rcases lt_trichotomy (gapIdx K hK l) (gapIdx K hK l') with h1 | h1 | h1
      · exact absurd (hll' ▸ Finset.mem_insert_self _ _) (hlater _ _ h1)
      · exact h1
      · exact absurd (hll'.symm ▸ Finset.mem_insert_self _ _) (hlater _ _ h1)
    have h2 := congrArg Fin.val key
    rwa [gapIdx_val_of_lt hK hl, gapIdx_val_of_lt hK hl'] at h2
  · intro j hj l hl hjl
    have hlt : gapIdx K hK j < gapIdx K hK l := by
      rw [Fin.lt_def, gapIdx_val_of_lt hK hj, gapIdx_val_of_lt hK hl]; exact hjl
    simp only [privTests, pcTest_sel]
    exact hlater _ _ hlt
  · intro j _
    simp only [privTests]
    unfold pcTest
    split_ifs with hc
    · refine priv_good_mono (dvdTest_good h εs s _ 0 hB0 hsJ _) (priv_log_le (by positivity) ?_ ?_)
      · have h1 : ((pcSteps n k Lmax (δ (gapIdx K hK j))).card : ℝ) ≤
            2 * ((n + k * (Lmax + 1) : ℕ) : ℝ) := by
          have := Finset.card_le_univ (pcSteps n k Lmax (δ (gapIdx K hK j)))
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
          have h2 : ((pcSteps n k Lmax (δ (gapIdx K hK j))).card : ℝ) ≤
              (((n + k * (Lmax + 1)) * 2 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h2 ⊢
          linarith
        have h3 : 0 ≤ (h : ℝ) * Real.exp B ^ J := by positivity
        simp only [Int.cast_zero, abs_zero, zero_add]
        nlinarith
      · have : 0 ≤ 2 * ((n + k * (Lmax + 1) : ℕ) : ℝ) * h * Real.exp B ^ J := by positivity
        linarith
    · exact linTest_good h εs s _ 0 _ _ (hmod _ (by simpa using hc))

end assemble

/-- `K` elements of `I` enumerated with strictly increasing injective key `κ`. -/
theorem priv_enum {α : Type*} {I : Finset α} (κ : α → ℕ) (hκ : Set.InjOn κ I) {K : ℕ}
    (hK : K ≤ I.card) : ∃ pk : Fin K → α, (∀ a, pk a ∈ I) ∧ ∀ a b, a < b → κ (pk a) < κ (pk b) := by
  set S := I.image κ with hS
  have hcard : S.card = I.card := Finset.card_image_of_injOn hκ
  have hlt : ∀ a : Fin K, (a : ℕ) < S.card := fun a => lt_of_lt_of_le a.2 (hK.trans hcard.symm.le)
  have ht : ∀ a : Fin K, ∃ x ∈ I, κ x = S.orderEmbOfFin rfl ⟨a, hlt a⟩ := fun a =>
    Finset.mem_image.1 (S.orderEmbOfFin_mem rfl _)
  choose pk hpk hpkκ using ht
  refine ⟨pk, hpk, fun a b hab => ?_⟩
  rw [hpkκ, hpkκ]
  exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hab)

/-- Codes chosen on a class `I` with an injective key `κ`, such that no test uses the selected
coordinate of a test with larger key, give a family as in `PrivFam`. -/
theorem priv_class_fam {n k Lmax r : ℕ} (h : ℕ) (εs : Fin (n + k * (Lmax + 1)) → Bool)
    (s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)) (f : Fin r → ℕ) (I : Finset (Fin k))
    (κ : Fin k → ℕ) (hκ : Set.InjOn κ I) {K : ℕ} (hKI : K ≤ I.card)
    (cd : Fin k → PrivCode n k Lmax r)
    (hholds : ∀ i ∈ I, (pcTest n k Lmax h εs s (cd i)).Holds f)
    (hmod : ∀ i ∈ I, (cd i).1 = false → (cd i).2.2.1 ≠ (cd i).2.1)
    (hlater : ∀ i ∈ I, ∀ i' ∈ I, κ i < κ i' →
      (cd i').2.1 ∉ testCoords s (pcSteps n k Lmax (cd i)) (cd i).2.1 (cd i).2.2.1) :
    ∃ δ : Fin K → PrivCode n k Lmax r, PrivFam h εs s f δ := by
  obtain ⟨pk, hpk, hmono⟩ := priv_enum κ hκ hKI
  exact ⟨fun a => cd (pk a), fun a => hholds _ (hpk a), fun a => hmod _ (hpk a),
    fun a b hab => hlater _ (hpk a) _ (hpk b) (hmono a b hab)⟩

/-- A choice function on a finite set, with a default value elsewhere. -/
theorem priv_choose {α β : Type*} (S : Finset α) (P : α → β → Prop) (d₀ : α → β)
    (hP : ∀ a ∈ S, ∃ b, P a b) : ∃ g : α → β, ∀ a ∈ S, P a (g a) :=
  ⟨fun a => if hx : ∃ b, P a b then hx.choose else d₀ a, fun a ha => by
    simp only [dif_pos (hP a ha)]
    exact (hP a ha).choose_spec⟩

section mk

variable (n k Lmax : ℕ) {r : ℕ} (h : ℕ) (εs : Fin (n + k * (Lmax + 1)) → Bool)
  (s : Fin (n + k * (Lmax + 1)) → Finset (Fin r)) (f : Fin r → ℕ)

theorem mk_holds_dvd (t : Bool) (sel modc : Fin r) {u v : ℕ} (i₁ : Fin k) {a₁ b₁ : ℕ}
    (i₂ : Fin k) {b₂ : ℕ} (ht : t = true) (hu : u ≤ n) (hv : v ≤ n) (ha₁ : a₁ ≤ Lmax)
    (hb₁ : b₁ ≤ Lmax) (hb₂ : b₂ ≤ Lmax)
    (hsel : sel ∉ stepCoords s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂))
    (hne : stepDisp h εs s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) f ≠ 0)
    (hdvd : ((f sel : ℕ) : ℤ) ∣ stepDisp h εs s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) f) :
    (pcTest n k Lmax h εs s (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂)).Holds f := by
  have hP := pcSteps_mkCode n k Lmax t sel modc i₁ i₂ hu hv ha₁ hb₁ hb₂
  exact pcTest_holds_dvd h εs s f _ ht (by rw [hP]; exact hsel) (by rw [hP]; exact hne)
    (by rw [hP]; exact hdvd)

theorem mk_holds_lin (t : Bool) (sel modc : Fin r) {u v : ℕ} (i₁ : Fin k) {a₁ b₁ : ℕ}
    (i₂ : Fin k) {b₂ : ℕ} (ht : t = false) (hu : u ≤ n) (hv : v ≤ n) (ha₁ : a₁ ≤ Lmax)
    (hb₁ : b₁ ≤ Lmax) (hb₂ : b₂ ≤ Lmax)
    (ha : ¬ ((f modc : ℕ) : ℤ) ∣
      (linTest h εs s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) 0 sel modc).a f)
    (hd : ((f modc : ℕ) : ℤ) ∣ stepDisp h εs s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂) f) :
    (pcTest n k Lmax h εs s (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂)).Holds f := by
  have hP := pcSteps_mkCode n k Lmax t sel modc i₁ i₂ hu hv ha₁ hb₁ hb₂
  exact pcTest_holds_lin h εs s f _ ht (by rw [hP]; exact ha) (by rw [hP]; exact hd)

theorem mk_not_mem (j : Fin r) (t : Bool) (sel modc : Fin r) {u v : ℕ} (i₁ : Fin k)
    {a₁ b₁ : ℕ} (i₂ : Fin k) {b₂ : ℕ} (hu : u ≤ n) (hv : v ≤ n) (ha₁ : a₁ ≤ Lmax)
    (hb₁ : b₁ ≤ Lmax) (hb₂ : b₂ ≤ Lmax) (h1 : j ≠ sel) (h2 : j ≠ modc)
    (h3 : j ∉ stepCoords s (privSteps n k Lmax u v i₁ a₁ b₁ i₂ b₂)) :
    j ∉ testCoords s (pcSteps n k Lmax (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂))
      (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂).2.1
      (mkCode n k Lmax t sel modc u v i₁ a₁ b₁ i₂ b₂).2.2.1 := by
  rw [pcSteps_mkCode n k Lmax t sel modc i₁ i₂ hu hv ha₁ hb₁ hb₂]
  exact priv_not_mem_testCoords h1 h2 h3

end mk

/-! ### Witness data -/

/-- Absence of the prime `q` from the line steps before the vertex `a` (`dir = true`) or from
the line steps from `a` on (`dir = false`). -/
def privAbs (n : ℕ) (lab : ℕ → ℕ) (a q : ℕ) (dir : Bool) : Prop :=
  if dir then ∀ t < a, ¬ q ∣ lab t else ∀ t, a ≤ t → t < n → ¬ q ∣ lab t

/-- Segment absence, for the line segment between `a'` and `a` of a later witness: `q` absent
from the side of `a` that contains the segment. -/
theorem priv_seg_one {n : ℕ} {lab : ℕ → ℕ} {a a' q : ℕ} (dir : Bool)
    (hatt : if dir then a' ≤ a else a ≤ a') (habs : privAbs n lab a q dir) :
    ∀ t < n, min a' a ≤ t → t < max a' a → ¬ q ∣ lab t := by
  intro t htn h1 h2
  cases dir
  · simp only [privAbs, Bool.false_eq_true, ↓reduceIte] at hatt habs
    exact habs t (by omega) htn
  · simp only [privAbs, ↓reduceIte] at hatt habs
    exact habs t (by omega)

/-- Segment absence for a later selected witness (attachment `a''`). -/
theorem priv_seg_two {n : ℕ} {lab : ℕ → ℕ} {a a' a'' q : ℕ} (dir : Bool)
    (hatt : if dir then a' ≤ a else a ≤ a') (hatt' : if dir then a ≤ a'' else a'' ≤ a)
    (habs : privAbs n lab a'' q dir) :
    ∀ t < n, min a' a ≤ t → t < max a' a → ¬ q ∣ lab t := by
  intro t htn h1 h2
  cases dir
  · simp only [privAbs, Bool.false_eq_true, ↓reduceIte] at hatt hatt' habs
    exact habs t (by omega) htn
  · simp only [privAbs, ↓reduceIte] at hatt hatt' habs
    exact habs t (by omega)

theorem priv_p_mem_supp (σ : PathSpec) : σ.p ∈ σ.supp := Finset.mem_insert_self _ _

theorem priv_mem_supp {σ : PathSpec} {q t : ℕ} (ht : t < σ.m)
    (hq : q ∈ (σ.lab t).primeFactors) : q ∈ σ.supp :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 ht, hq⟩)

theorem priv_not_mem_supp {σ : PathSpec} {q t : ℕ} (ht : t < σ.m)
    (hq : q ∉ σ.supp) : q ∉ (σ.lab t).primeFactors := fun h1 =>
  hq (priv_mem_supp ht h1)

/-- The witness data of OAI Lemma 15.2 on an encoded line with a list: witness entries `W` with
attachment vertices `att`, jointly qualifying at `x`, with private primes `q` outside the fixed
set (so each occurs at most once on the line), tail primes `tp` as in Lemma 13.5, and the
coordinates `jq, jt, jp` of `q`, `tp` and the extra primes. -/
structure PrivWD (h : ℕ) (B : ℝ) (D : Finset ℕ) {n k Lmax r : ℕ} (E : PrivEnc n k Lmax r) where
  /-- The witness entries -/
  W : Finset (Fin k)
  /-- The attachment vertices -/
  att : Fin k → ℕ
  /-- The common qualification point -/
  x : ℤ
  /-- The private primes -/
  q : Fin k → ℕ
  /-- The tail primes -/
  tp : Fin k → ℕ
  /-- The coordinate of the private prime -/
  jq : Fin k → Fin r
  /-- The coordinate of the tail prime -/
  jt : Fin k → Fin r
  /-- The coordinate of the extra prime -/
  jp : Fin k → Fin r
  hjq : ∀ i ∈ W, E.f (jq i) = q i
  hjt : ∀ i ∈ W, E.f (jt i) = tp i
  hjp : ∀ i ∈ W, E.f (jp i) = (E.σ i).p
  att_le : ∀ i ∈ W, att i ≤ n
  valid : ∀ i ∈ W, (E.σ i).Valid h B Lmax D
  qual : ∀ i ∈ W, (E.σ i).Qual h (x + pathOff h E.sg E.lab (att i))
  q_supp : ∀ i ∈ W, q i ∈ (E.σ i).supp
  q_priv : ∀ i ∈ W, ∀ i' ∈ W, i' ≠ i → q i ∉ (E.σ i').supp
  q_line : ∀ i ∈ W, privAbs n E.lab (att i) (q i) true ∨ privAbs n E.lab (att i) (q i) false
  tp_prime : ∀ i ∈ W, (tp i).Prime
  tp_dvd : ∀ i ∈ W, tp i ∣ (E.σ i).lab (E.σ i).tailStart
  tp_abs : ∀ i ∈ W, ∀ t < (E.σ i).tailStart, ¬ tp i ∣ (E.σ i).lab t
  tp_suf : ∀ i ∈ W,
    ¬ ((E.σ i).p : ℤ) ∣ PathSpec.coefIn h (E.σ i) (tp i) (Finset.Ico (E.σ i).i0 (E.σ i).m)
  tp_pre : ∀ i ∈ W, ∀ q', q'.Prime → (∃ t < (E.σ i).tailStart, q' ∣ (E.σ i).lab t) →
    ¬ (tp i : ℤ) ∣ PathSpec.coefIn h (E.σ i) q' (Finset.Ico 0 (E.σ i).tailStart)
  hh : 0 < h
  hph : ∀ i ∈ W, h < (E.σ i).p
  hpL : ∀ i ∈ W, Lmax < (E.σ i).p
  hD0 : ∀ d ∈ D, d ≠ 0

namespace PrivWD

variable {h : ℕ} {B : ℝ} {D : Finset ℕ} {n k Lmax r : ℕ} {E : PrivEnc n k Lmax r}
  (d : PrivWD h B D E)

theorem m_pos {i : Fin k} (hi : i ∈ d.W) : 1 ≤ (E.σ i).m := (d.valid i hi).1

theorem m_le {i : Fin k} (hi : i ∈ d.W) : (E.σ i).m ≤ Lmax := (d.valid i hi).2.1

theorem lab_ne {i : Fin k} (hi : i ∈ d.W) {t : ℕ} (ht : t < (E.σ i).m) :
    (E.σ i).lab t ≠ 0 := d.hD0 _ ((d.valid i hi).2.2.1 t ht)

theorem p_band {i : Fin k} (hi : i ∈ d.W) : (E.σ i).p ∈ bandSet B := (d.valid i hi).2.2.2.2.1

theorem p_ndvd {i : Fin k} (hi : i ∈ d.W) {t : ℕ} (ht : t < (E.σ i).m) :
    ¬ (E.σ i).p ∣ (E.σ i).lab t := (d.valid i hi).2.2.2.2.2.1 t ht

theorem i0_lt {i : Fin k} (hi : i ∈ d.W) : (E.σ i).i0 < (E.σ i).m :=
  (d.valid i hi).2.2.2.2.2.2.1

theorem p_dvd {i : Fin k} (hi : i ∈ d.W) :
    ((E.σ i).p : ℤ) ∣ (E.σ i).off h (E.σ i).m - (E.σ i).off h (E.σ i).i0 :=
  (d.valid i hi).2.2.2.2.2.2.2

theorem T_lt {i : Fin k} (hi : i ∈ d.W) : (E.σ i).tailStart < (E.σ i).m := by
  have := PathSpec.tailStart_le (E.σ i); have := d.m_pos hi; omega

theorem supp_prime {i : Fin k} (hi : i ∈ d.W) {q : ℕ} (hq : q ∈ (E.σ i).supp) : q.Prime := by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact bandSet_prime (d.p_band hi)
  · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hq
    exact Nat.prime_of_mem_primeFactors ht

theorem tp_mem_supp {i : Fin k} (hi : i ∈ d.W) : d.tp i ∈ (E.σ i).supp :=
  priv_mem_supp (d.T_lt hi)
    (Nat.mem_primeFactors.2 ⟨d.tp_prime i hi, d.tp_dvd i hi, d.lab_ne hi (d.T_lt hi)⟩)

theorem tp_ne_p {i : Fin k} (hi : i ∈ d.W) : d.tp i ≠ (E.σ i).p := fun h1 =>
  d.p_ndvd hi (d.T_lt hi) (h1 ▸ d.tp_dvd i hi)

theorem qual_cur {i : Fin k} (hi : i ∈ d.W) {q t : ℕ} (ht : t < (E.σ i).m)
    (hd : q ∣ (E.σ i).lab t) :
    (q : ℤ) ∣ d.x + pathOff h E.sg E.lab (d.att i) + (E.σ i).off h t :=
  PathSpec.qual_dvd_cur h (d.qual i hi) ht hd

/-- A prime of the support of a witness is active at one of its vertices (its start if it is
the extra prime, the origin of an edge carrying it otherwise). -/
theorem active {i : Fin k} (hi : i ∈ d.W) {q : ℕ} (hq : q ∈ (E.σ i).supp) :
    ∃ v ≤ (E.σ i).m, (q : ℤ) ∣ d.x + pathOff h E.sg E.lab (d.att i) + (E.σ i).off h v := by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact ⟨0, Nat.zero_le _, by simpa using (d.qual i hi).1⟩
  · obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.1 hq
    exact ⟨t, (Finset.mem_range.1 ht).le,
      d.qual_cur hi (Finset.mem_range.1 ht) (Nat.dvd_of_mem_primeFactors hqt)⟩

/-- The intrinsic suffix displacement `z_m − z_{i₀}` of a witness. -/
theorem suffix_disp {i : Fin k} (hi : i ∈ d.W) :
    stepDisp h E.εs E.s (privSteps n k Lmax 0 0 i (E.σ i).i0 (E.σ i).m i 0) E.f =
      (E.σ i).off h (E.σ i).m - (E.σ i).off h (E.σ i).i0 := by
  rw [E.stepDisp_steps h (Nat.zero_le _) (Nat.zero_le _) i i (d.i0_lt hi).le le_rfl (d.m_le hi)
    (Nat.zero_le _) (d.m_le hi)]
  simp

/-! #### Orders on the witnesses -/

/-- The order key: by attachment vertex, then entry index (`dir = true`), or reversed. -/
def key (dir : Bool) (i : Fin k) : ℕ :=
  if dir then d.att i * k + i else (n + 1) * k - (d.att i * k + i)

theorem ord_lt {i : Fin k} (hi : i ∈ d.W) : d.att i * k + i < (n + 1) * k := by
  have h1 := d.att_le i hi
  have h2 := i.2
  calc d.att i * k + i < d.att i * k + k := by omega
    _ = (d.att i + 1) * k := by ring
    _ ≤ (n + 1) * k := Nat.mul_le_mul_right _ (by omega)

theorem ord_inj {i i' : Fin k} (h1 : d.att i * k + i = d.att i' * k + i') : i = i' := by
  have e1 : (d.att i * k + i) % k = (i : ℕ) := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have e2 : (d.att i' * k + i') % k = (i' : ℕ) := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.2]
  exact Fin.ext (by rw [← e1, ← e2, h1])

theorem key_inj (dir : Bool) : Set.InjOn (d.key dir) d.W := by
  intro i hi i' hi' hkey
  simp only [key] at hkey
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hkey
    have := d.ord_lt hi; have := d.ord_lt hi'
    exact d.ord_inj (by omega)
  · simp only [↓reduceIte] at hkey
    exact d.ord_inj hkey

theorem ord_att {i i' : Fin k} (h1 : d.att i * k + i < d.att i' * k + i') :
    d.att i ≤ d.att i' := by
  by_contra hc
  push Not at hc
  have e1 : (d.att i' + 1) * k ≤ d.att i * k := Nat.mul_le_mul_right _ hc
  have e2 := i'.2
  rw [add_mul, one_mul] at e1
  omega

theorem key_att (dir : Bool) {i i' : Fin k} (hi : i ∈ d.W) (hi' : i' ∈ d.W)
    (hlt : d.key dir i < d.key dir i') :
    if dir then d.att i ≤ d.att i' else d.att i' ≤ d.att i := by
  cases dir
  · simp only [key, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have := d.ord_lt hi; have := d.ord_lt hi'
    exact d.ord_att (by omega)
  · simp only [key, ↓reduceIte] at hlt ⊢
    exact d.ord_att hlt

/-! #### The three cases -/

/-- Witnesses whose private prime is the extra prime or occurs only in the constant tail. -/
def clsA : Finset (Fin k) :=
  d.W.filter fun i => d.q i = (E.σ i).p ∨
    ∀ t < (E.σ i).m, d.q i ∣ (E.σ i).lab t → (E.σ i).tailStart ≤ t

/-- Witnesses whose tail prime is absent from every earlier witness. -/
def clsB (dir : Bool) : Finset (Fin k) :=
  d.W.filter fun i => ∀ i' ∈ d.W, d.key dir i' < d.key dir i → d.tp i ∉ (E.σ i').supp

/-- Witnesses with a private prime before the tail, a tail prime in an earlier witness, and the
private prime absent from the line on the side of the earlier witnesses. -/
def clsC (dir : Bool) : Finset (Fin k) :=
  d.W.filter fun i => i ∉ d.clsA ∧
    (∃ i' ∈ d.W, d.key dir i' < d.key dir i ∧ d.tp i ∈ (E.σ i').supp) ∧
    privAbs n E.lab (d.att i) (d.q i) dir

theorem cover : d.W ⊆ d.clsA ∪ d.clsB true ∪ d.clsB false ∪ d.clsC true ∪ d.clsC false := by
  intro i hi
  simp only [Finset.mem_union]
  by_cases hA : i ∈ d.clsA
  · exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
  by_cases hBt : i ∈ d.clsB true
  · exact Or.inl (Or.inl (Or.inl (Or.inr hBt)))
  by_cases hBf : i ∈ d.clsB false
  · exact Or.inl (Or.inl (Or.inr hBf))
  have hex : ∀ dir, i ∉ d.clsB dir →
      ∃ i' ∈ d.W, d.key dir i' < d.key dir i ∧ d.tp i ∈ (E.σ i').supp := by
    intro dir hB
    have h1 : ¬ ∀ i' ∈ d.W, d.key dir i' < d.key dir i → d.tp i ∉ (E.σ i').supp :=
      fun h2 => hB (Finset.mem_filter.2 ⟨hi, h2⟩)
    push Not at h1
    exact h1
  rcases d.q_line i hi with hl | hl
  · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hi, hA, hex true hBt, hl⟩))
  · exact Or.inr (Finset.mem_filter.2 ⟨hi, hA, hex false hBf, hl⟩)

theorem pigeon {K : ℕ} (hK : 5 * K ≤ d.W.card) :
    K ≤ d.clsA.card ∨ K ≤ (d.clsB true).card ∨ K ≤ (d.clsB false).card ∨
      K ≤ (d.clsC true).card ∨ K ≤ (d.clsC false).card := by
  have h1 := Finset.card_le_card d.cover
  have e1 := Finset.card_union_le (d.clsA ∪ d.clsB true ∪ d.clsB false ∪ d.clsC true)
    (d.clsC false)
  have e2 := Finset.card_union_le (d.clsA ∪ d.clsB true ∪ d.clsB false) (d.clsC true)
  have e3 := Finset.card_union_le (d.clsA ∪ d.clsB true) (d.clsB false)
  have e4 := Finset.card_union_le d.clsA (d.clsB true)
  omega

/-- Case 1 of the proof: private primes in intrinsic suffix constraints. -/
theorem fam_A {K : ℕ} (hK : K ≤ d.clsA.card) :
    ∃ δ : Fin K → PrivCode n k Lmax r, PrivFam h E.εs E.s E.f δ := by
  have hW : ∀ i ∈ d.clsA, i ∈ d.W := fun i hi => (Finset.mem_filter.1 hi).1
  refine priv_class_fam h E.εs E.s E.f d.clsA (d.key true)
    ((d.key_inj true).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hK
    (fun i => mkCode n k Lmax (decide (d.q i = (E.σ i).p)) (d.jq i) (d.jp i) 0 0 i (E.σ i).i0
      (E.σ i).m i 0) ?_ ?_ ?_
  · intro i hi
    have hiW := hW i hi
    have hA := (Finset.mem_filter.1 hi).2
    have hi0 := (d.i0_lt hiW).le.trans (d.m_le hiW)
    by_cases hqp : d.q i = (E.σ i).p
    · refine mk_holds_dvd n k Lmax h E.εs E.s E.f _ _ _ i i (by simp [hqp]) (Nat.zero_le _)
        (Nat.zero_le _) hi0 (d.m_le hiW) (Nat.zero_le _) ?_ ?_ ?_
      · refine E.not_mem_stepCoords (d.jq i) i i le_rfl (Nat.zero_le _)
          (fun t _ _ h2 => by simp at h2) (fun t _ ht => ?_) (fun t ht => by omega)
        rw [d.hjq i hiW, hqp]
        exact fun hm => d.p_ndvd hiW ht (Nat.dvd_of_mem_primeFactors hm)
      · rw [d.suffix_disp hiW]
        intro h0
        have := (d.valid i hiW).2.2.2.1 _ le_rfl _ (d.i0_lt hiW).le (by linarith)
        have := d.i0_lt hiW
        omega
      · rw [d.suffix_disp hiW, d.hjq i hiW, hqp]
        exact d.p_dvd hiW
    · have hq_pr : (E.f (d.jq i)).Prime := by
        rw [d.hjq i hiW]; exact d.supp_prime hiW (d.q_supp i hiW)
      have hqA : ∀ t < (E.σ i).m, d.q i ∣ (E.σ i).lab t → (E.σ i).tailStart ≤ t :=
        hA.resolve_left hqp
      obtain ⟨t₀, ht₀, hqt₀⟩ : ∃ t < (E.σ i).m, d.q i ∣ (E.σ i).lab t := by
        rcases Finset.mem_insert.1 (d.q_supp i hiW) with h1 | h1
        · exact absurd h1 hqp
        · obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.1 h1
          exact ⟨t, Finset.mem_range.1 ht, Nat.dvd_of_mem_primeFactors hqt⟩
      have hT := d.T_lt hiW
      have hqT : d.q i ∣ (E.σ i).lab (E.σ i).tailStart := by
        rw [PathSpec.tailStart_spec _ _ le_rfl hT,
          ← PathSpec.tailStart_spec _ t₀ (hqA t₀ ht₀ hqt₀) ht₀]
        exact hqt₀
      have hqabs : ∀ t < (E.σ i).tailStart, ¬ d.q i ∣ (E.σ i).lab t := fun t ht hd => by
        have := hqA t (by omega) hd; omega
      refine mk_holds_lin n k Lmax h E.εs E.s E.f _ _ _ i i (by simp [hqp]) (Nat.zero_le _)
        (Nat.zero_le _) hi0 (d.m_le hiW) (Nat.zero_le _) ?_ ?_
      · rw [E.linTest_a h (d.jq i) (d.jp i) i i le_rfl (d.m_le hiW) (Nat.zero_le _) hq_pr
          (fun t ht => d.lab_ne hiW ht) (fun t _ _ h2 => by simp at h2) (fun t ht => by omega),
          d.hjq i hiW, d.hjp i hiW]
        exact PathSpec.coef_suffix_not_dvd h (d.valid i hiW) d.hh (d.hph i hiW) (d.hpL i hiW)
          hqT hqabs
      · rw [d.suffix_disp hiW, d.hjp i hiW]
        exact d.p_dvd hiW
  · intro i hi hc
    have hiW := hW i hi
    have hqp : d.q i ≠ (E.σ i).p := by simpa [mkCode] using hc
    show d.jp i ≠ d.jq i
    intro h1
    apply hqp
    rw [← d.hjq i hiW, ← h1, d.hjp i hiW]
  · intro i hi i' hi' hlt
    have hiW := hW i hi
    have hi'W := hW i' hi'
    have hne : i ≠ i' := fun h1 => by rw [h1] at hlt; exact lt_irrefl _ hlt
    have hpriv := d.q_priv i' hi'W i hiW hne
    have hi0 := (d.i0_lt hiW).le.trans (d.m_le hiW)
    refine mk_not_mem n k Lmax E.s (d.jq i') _ (d.jq i) (d.jp i) i i (Nat.zero_le _)
      (Nat.zero_le _) hi0 (d.m_le hiW) (Nat.zero_le _) ?_ ?_ ?_
    · intro h1; apply hpriv; rw [← d.hjq i' hi'W, h1, d.hjq i hiW]; exact d.q_supp i hiW
    · intro h1; apply hpriv; rw [← d.hjq i' hi'W, h1, d.hjp i hiW]; exact priv_p_mem_supp _
    · refine E.not_mem_stepCoords (d.jq i') i i le_rfl (Nat.zero_le _)
        (fun t _ _ h2 => by simp at h2) (fun t _ ht => ?_) (fun t ht => by omega)
      rw [d.hjq i' hi'W]
      exact priv_not_mem_supp ht hpriv

/-- Case 2 of the proof: tail primes first (`dir = true`) or last (`dir = false`) appearing
among the witnesses. -/
theorem fam_B (dir : Bool) {K : ℕ} (hK : K ≤ (d.clsB dir).card) :
    ∃ δ : Fin K → PrivCode n k Lmax r, PrivFam h E.εs E.s E.f δ := by
  have hW : ∀ i ∈ d.clsB dir, i ∈ d.W := fun i hi => (Finset.mem_filter.1 hi).1
  refine priv_class_fam h E.εs E.s E.f (d.clsB dir) (d.key dir)
    ((d.key_inj dir).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hK
    (fun i => mkCode n k Lmax false (d.jt i) (d.jp i) 0 0 i (E.σ i).i0 (E.σ i).m i 0) ?_ ?_ ?_
  · intro i hi
    have hiW := hW i hi
    have hi0 := (d.i0_lt hiW).le.trans (d.m_le hiW)
    refine mk_holds_lin n k Lmax h E.εs E.s E.f _ _ _ i i rfl (Nat.zero_le _) (Nat.zero_le _) hi0
      (d.m_le hiW) (Nat.zero_le _) ?_ ?_
    · rw [E.linTest_a h (d.jt i) (d.jp i) i i le_rfl (d.m_le hiW) (Nat.zero_le _)
        (by rw [d.hjt i hiW]; exact d.tp_prime i hiW) (fun t ht => d.lab_ne hiW ht)
        (fun t _ _ h2 => by simp at h2) (fun t ht => by omega), d.hjt i hiW, d.hjp i hiW]
      exact d.tp_suf i hiW
    · rw [d.suffix_disp hiW, d.hjp i hiW]
      exact d.p_dvd hiW
  · intro i hi _
    have hiW := hW i hi
    show d.jp i ≠ d.jt i
    intro h1
    apply d.tp_ne_p hiW
    rw [← d.hjt i hiW, ← h1, d.hjp i hiW]
  · intro i hi i' hi' hlt
    have hiW := hW i hi
    have hi'W := hW i' hi'
    have hB := (Finset.mem_filter.1 hi').2 i hiW hlt
    have hi0 := (d.i0_lt hiW).le.trans (d.m_le hiW)
    refine mk_not_mem n k Lmax E.s (d.jt i') false (d.jt i) (d.jp i) i i (Nat.zero_le _)
      (Nat.zero_le _) hi0 (d.m_le hiW) (Nat.zero_le _) ?_ ?_ ?_
    · intro h1; apply hB; rw [← d.hjt i' hi'W, h1, d.hjt i hiW]; exact d.tp_mem_supp hiW
    · intro h1; apply hB; rw [← d.hjt i' hi'W, h1, d.hjp i hiW]; exact priv_p_mem_supp _
    · refine E.not_mem_stepCoords (d.jt i') i i le_rfl (Nat.zero_le _)
        (fun t _ _ h2 => by simp at h2) (fun t _ ht => ?_) (fun t ht => by omega)
      rw [d.hjt i' hi'W]
      exact priv_not_mem_supp ht hB

/-- Case 3 of the proof: comparing two activities of a shared tail prime, (15.7). -/
theorem fam_C (dir : Bool) {K : ℕ} (hK : K ≤ (d.clsC dir).card) :
    ∃ δ : Fin K → PrivCode n k Lmax r, PrivFam h E.εs E.s E.f δ := by
  have hW : ∀ i ∈ d.clsC dir, i ∈ d.W := fun i hi => (Finset.mem_filter.1 hi).1
  have hC : ∀ i ∈ d.clsC dir, i ∉ d.clsA ∧
      (∃ i' ∈ d.W, d.key dir i' < d.key dir i ∧ d.tp i ∈ (E.σ i').supp) ∧
      privAbs n E.lab (d.att i) (d.q i) dir := fun i hi => (Finset.mem_filter.1 hi).2
  obtain ⟨e, he⟩ := priv_choose (d.clsC dir)
    (fun i i' => i' ∈ d.W ∧ d.key dir i' < d.key dir i ∧ d.tp i ∈ (E.σ i').supp) id
    (fun i hi => (hC i hi).2.1)
  obtain ⟨v, hv⟩ := priv_choose (d.clsC dir)
    (fun i v => v ≤ (E.σ (e i)).m ∧ (d.tp i : ℤ) ∣
      d.x + pathOff h E.sg E.lab (d.att (e i)) + (E.σ (e i)).off h v) (fun _ => 0)
    (fun i hi => d.active (he i hi).1 (he i hi).2.2)
  have hne : ∀ i ∈ d.clsC dir, e i ≠ i := fun i hi h1 => by
    have := (he i hi).2.1; rw [h1] at this; exact lt_irrefl _ this
  have hnotA : ∀ i ∈ d.clsC dir, d.q i ≠ (E.σ i).p ∧
      ∃ t < (E.σ i).tailStart, d.q i ∣ (E.σ i).lab t := by
    intro i hi
    have h0 : ¬ (d.q i = (E.σ i).p ∨
        ∀ t < (E.σ i).m, d.q i ∣ (E.σ i).lab t → (E.σ i).tailStart ≤ t) := fun h1 =>
      (hC i hi).1 (Finset.mem_filter.2 ⟨hW i hi, h1⟩)
    push Not at h0
    obtain ⟨h1, t, -, hdt, htT⟩ := h0
    exact ⟨h1, t, htT, hdt⟩
  have hseg1 : ∀ i ∈ d.clsC dir, ∀ t < n, min (d.att (e i)) (d.att i) ≤ t →
      t < max (d.att (e i)) (d.att i) → ¬ d.q i ∣ E.lab t := fun i hi =>
    priv_seg_one dir (d.key_att dir (he i hi).1 (hW i hi) (he i hi).2.1) (hC i hi).2.2
  have hseg2 : ∀ i ∈ d.clsC dir, ∀ i'' ∈ d.clsC dir, d.key dir i < d.key dir i'' →
      ∀ t < n, min (d.att (e i)) (d.att i) ≤ t → t < max (d.att (e i)) (d.att i) →
        ¬ d.q i'' ∣ E.lab t := fun i hi i'' hi'' hlt =>
    priv_seg_two dir (d.key_att dir (he i hi).1 (hW i hi) (he i hi).2.1)
      (d.key_att dir (hW i hi) (hW i'' hi'') hlt) (hC i'' hi'').2.2
  refine priv_class_fam h E.εs E.s E.f (d.clsC dir) (d.key dir)
    ((d.key_inj dir).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hK
    (fun i => mkCode n k Lmax false (d.jq i) (d.jt i) (d.att (e i)) (d.att i) i 0
      (E.σ i).tailStart (e i) (v i)) ?_ ?_ ?_
  · intro i hi
    have hiW := hW i hi
    have heW := (he i hi).1
    obtain ⟨-, t₀, ht₀, hqt₀⟩ := hnotA i hi
    have hT := d.T_lt hiW
    have hvle := (hv i hi).1
    have hq_pr : (E.f (d.jq i)).Prime := by
      rw [d.hjq i hiW]; exact d.supp_prime hiW (d.q_supp i hiW)
    refine mk_holds_lin n k Lmax h E.εs E.s E.f _ _ _ i (e i) rfl (d.att_le _ heW)
      (d.att_le _ hiW) (Nat.zero_le _) (hT.le.trans (d.m_le hiW)) (hvle.trans (d.m_le heW)) ?_ ?_
    · have ha := E.linTest_a h (d.jq i) (d.jt i) (u := d.att (e i)) (v := d.att i) (a₁ := 0) i (e i)
        hT.le (d.m_le hiW) hvle hq_pr (fun t ht => d.lab_ne hiW ht)
        (fun t htn h1 h2 hm => by
          rw [d.hjq i hiW] at hm
          exact hseg1 i hi t htn h1 h2 (Nat.dvd_of_mem_primeFactors hm))
        (fun t ht => by
          rw [d.hjq i hiW]
          exact priv_not_mem_supp (by omega) (d.q_priv i hiW (e i) heW (hne i hi)))
      rw [ha, d.hjq i hiW, d.hjt i hiW]
      exact d.tp_pre i hiW (d.q i) (d.supp_prime hiW (d.q_supp i hiW)) ⟨t₀, ht₀, hqt₀⟩
    · rw [E.stepDisp_steps h (d.att_le _ heW) (d.att_le _ hiW) i (e i) (Nat.zero_le _) hT.le
        (d.m_le hiW) hvle (d.m_le heW), d.hjt i hiW]
      have h1 := d.qual_cur hiW hT (d.tp_dvd i hiW)
      have h2 := (hv i hi).2
      have h3 := dvd_sub h1 h2
      simp only [PathSpec.off_zero, sub_zero]
      convert h3 using 1
      ring
  · intro i hi _
    have hiW := hW i hi
    obtain ⟨-, t₀, ht₀, hqt₀⟩ := hnotA i hi
    show d.jt i ≠ d.jq i
    intro h1
    have h2 : d.tp i = d.q i := by rw [← d.hjt i hiW, h1, d.hjq i hiW]
    exact d.tp_abs i hiW t₀ ht₀ (h2 ▸ hqt₀)
  · intro i hi i'' hi'' hlt
    have hiW := hW i hi
    have hi''W := hW i'' hi''
    have heW := (he i hi).1
    have hT := d.T_lt hiW
    have hvle := (hv i hi).1
    have hne1 : i ≠ i'' := fun h1 => by rw [h1] at hlt; exact lt_irrefl _ hlt
    have hne2 : e i ≠ i'' := fun h1 => by
      have := (he i hi).2.1; rw [h1] at this; exact lt_asymm this hlt
    have hpriv := d.q_priv i'' hi''W i hiW hne1
    have hpriv' := d.q_priv i'' hi''W (e i) heW hne2
    refine mk_not_mem n k Lmax E.s (d.jq i'') false (d.jq i) (d.jt i) i (e i) (d.att_le _ heW)
      (d.att_le _ hiW) (Nat.zero_le _) (hT.le.trans (d.m_le hiW)) (hvle.trans (d.m_le heW))
      ?_ ?_ ?_
    · intro h1; apply hpriv; rw [← d.hjq i'' hi''W, h1, d.hjq i hiW]; exact d.q_supp i hiW
    · intro h1; apply hpriv; rw [← d.hjq i'' hi''W, h1, d.hjt i hiW]; exact d.tp_mem_supp hiW
    · refine E.not_mem_stepCoords (d.jq i'') i (e i) hT.le hvle (fun t htn h1 h2 hm => ?_)
        (fun t _ ht => ?_) (fun t ht => ?_)
      · rw [d.hjq i'' hi''W] at hm
        exact hseg2 i hi i'' hi'' hlt t htn h1 h2 (Nat.dvd_of_mem_primeFactors hm)
      · rw [d.hjq i'' hi''W]
        exact priv_not_mem_supp (by omega) hpriv
      · rw [d.hjq i'' hi''W]
        exact priv_not_mem_supp (by omega) hpriv'

/-- OAI Lemma 15.2 for abstract witness data: if there are at least `5K` witnesses, `K` of
them supply a family of codes as in `PrivFam`. -/
theorem fam_exists {K : ℕ} (hK : 5 * K ≤ d.W.card) :
    ∃ δ : Fin K → PrivCode n k Lmax r, PrivFam h E.εs E.s E.f δ := by
  rcases d.pigeon hK with h1 | h1 | h1 | h1 | h1
  · exact d.fam_A h1
  · exact d.fam_B true h1
  · exact d.fam_B false h1
  · exact d.fam_C true h1
  · exact d.fam_C false h1

end PrivWD

/-! ### The tests supplied by a line with an error list -/

theorem priv_entAt_cases (L : Finset (ℕ × PathSpec)) (i : ℕ) :
    entAt L i ∈ L ∨ entAt L i = padEntry := by
  by_cases hi : i < L.card
  · exact Or.inl (entAt_mem hi)
  · exact Or.inr (entAt_of_ge (by omega))

theorem priv_extLab_ne {n : ℕ} {D : Finset ℕ} (hD0 : ∀ d ∈ D, d ≠ 0) (e : Fin n → D) (t : ℕ) :
    extLab e t ≠ 0 := by
  by_cases ht : t < n
  · exact hD0 _ (extLab_mem e ht)
  · simp [extLab, ht]

/-- The slot labels of a line with a list of entries are squarefree with at most `J` prime
factors. -/
theorem priv_listTuple_ok (h : ℕ) {B : ℝ} {D : Finset ℕ} {J : ℕ} (hDok : LabelsOK B D J)
    (hJ1 : 1 ≤ J) {n k Lmax : ℕ} (e : Fin n → D) {L : Finset (ℕ × PathSpec)}
    (hL : L ⊆ entrySet h B n Lmax D) (u : Fin (n + k * (Lmax + 1))) :
    Squarefree (listTuple n k Lmax (extLab e) L u) ∧
      (listTuple n k Lmax (extLab e) L u).primeFactors.card ≤ J := by
  unfold listTuple
  split_ifs with h1 h2 h3
  · rw [extLab_of_lt e h1]
    exact ⟨(hDok _ (e _).2).1, (hDok _ (e _).2).2.2⟩
  · rcases priv_entAt_cases L (((u : ℕ) - n) / (Lmax + 1)) with hc | hc
    · have hd := (mem_entrySet.1 (hL hc)).2.2.1.2.2.1 _ h3
      exact ⟨(hDok _ hd).1, (hDok _ hd).2.2⟩
    · rw [hc] at h3; simp [padEntry] at h3
  · exact ⟨squarefree_one, by simp⟩
  · rcases priv_entAt_cases L (((u : ℕ) - n) / (Lmax + 1)) with hc | hc
    · have hp := bandSet_prime (mem_entrySet.1 (hL hc)).2.2.1.2.2.2.2.1
      refine ⟨hp.squarefree, ?_⟩
      rw [hp.primeFactors, Finset.card_singleton]
      exact hJ1
    · rw [hc]; simp [padEntry]

/-- The encoded line with a list (`listTuple`, `listStruct`). -/
def privEnc {n k Lmax : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (L : Finset (ℕ × PathSpec)) (hsq : ∀ u, Squarefree (listTuple n k Lmax (extLab e) L u)) :
    PrivEnc n k Lmax (tupR (listTuple n k Lmax (extLab e) L)) where
  sg := extSgn ε
  lab := extLab e
  σ := fun i => (entAt L i).2
  εs := slotSgn (listStruct k Lmax ε L)
  s := tupShape (listTuple n k Lmax (extLab e) L)
  f := tupF (listTuple n k Lmax (extLab e) L)
  g := listTuple n k Lmax (extLab e) L
  dec := fun u => congrFun (decode_tup hsq) u
  shape := fun u j => by simp [tupShape]
  g_line := fun t => listTuple_lineSlot _ _ t
  ε_line := fun t => by rw [slotSgn_listStruct_lineSlot]; simp [extSgn]
  g_spec := fun i t => by
    have : t.castSucc = ⟨t, by omega⟩ := Fin.ext rfl
    rw [this, listTuple_specSlot _ _ i t t.2]
  ε_spec := fun i t => by
    have : t.castSucc = ⟨t, by omega⟩ := Fin.ext rfl
    rw [this, slotSgn_listStruct_specSlot _ _ i t t.2]

/-- OAI Lemma 15.2 on a line with a list of the error class: a family of `K ≤ t₀/5` codes as in
`PrivFam` on the encoded prime values. -/
theorem priv_tests_exist (h : ℕ) {B : ℝ} {D : Finset ℕ} {J : ℕ} (hDok : LabelsOK B D J)
    (hJ1 : 1 ≤ J) (hbin : ∀ d ∈ D, ∀ d' ∈ D, d < 2 * d') (hh : 0 < h)
    (hhS : ∀ p ∈ bandSet B, h < p) {n k Lmax K : ℕ} (hLS : ∀ p ∈ bandSet B, Lmax < p)
    (hK : 0 < K) (hK5 : 5 * K ≤ oaiT0 B) (ε : Fin n → Bool) (e : Fin n → D)
    (L : Finset (ℕ × PathSpec)) (hL : L ⊆ entrySet h B n Lmax D) (hLk : L.card ≤ k)
    (hcl : ErrCls h B ε e L) :
    ∃ δ : Fin K → PrivCode n k Lmax (tupR (listTuple n k Lmax (extLab e) L)),
      PrivFam h (slotSgn (listStruct k Lmax ε L)) (tupShape (listTuple n k Lmax (extLab e) L))
        (tupF (listTuple n k Lmax (extLab e) L)) δ := by
  set g := listTuple n k Lmax (extLab e) L with hg
  have hok := priv_listTuple_ok h hDok hJ1 e hL (k := k)
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hDok d hd).1
  have hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd => (hDok d hd).2.1
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd => (hsq d hd).ne_zero
  obtain ⟨⟨x, hx⟩, W₀, hW₀L, hW₀card, hpriv⟩ := hcl
  set W : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k => (i : ℕ) < L.card ∧ entAt L i ∈ W₀ with hWdef
  have hWmem : ∀ i ∈ W, (i : ℕ) < L.card ∧ entAt L i ∈ W₀ := fun i hi =>
    (Finset.mem_filter.1 hi).2
  have hWent : ∀ i ∈ W, entAt L i ∈ entrySet h B n Lmax D := fun i hi =>
    hL (hW₀L (hWmem i hi).2)
  have hV : ∀ i ∈ W, (entAt L i).2.Valid h B Lmax D := fun i hi =>
    (mem_entrySet.1 (hWent i hi)).2.2.1
  have hP : ∀ i ∈ W, (entAt L i).2.Primitive h B Lmax D := fun i hi =>
    (mem_entrySet.1 (hWent i hi)).2.2.2
  have hcard : W.card = W₀.card := by
    refine Finset.card_bij (fun i _ => entAt L i) (fun i hi => (hWmem i hi).2) ?_ ?_
    · intro i hi i' hi' h1
      exact Fin.ext (entAt_injOn (hWmem i hi).1 (hWmem i' hi').1 h1)
    · intro c hc
      obtain ⟨j, hj, hjc⟩ := exists_entAt (hW₀L hc)
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hjc ▸ hc⟩, hjc⟩
  -- private primes
  choose! qc hqc_supp hqc_F hqc_priv using hpriv
  -- tail primes (Lemma 13.5)
  have htail : ∀ i ∈ W, ∃ r, r.Prime ∧ r ∈ bandSet B ∧
      r ∣ (entAt L i).2.lab (entAt L i).2.tailStart ∧
      (∀ t < (entAt L i).2.tailStart, ¬ r ∣ (entAt L i).2.lab t) ∧
      ¬ ((entAt L i).2.p : ℤ) ∣
        PathSpec.coefIn h (entAt L i).2 r (Finset.Ico (entAt L i).2.i0 (entAt L i).2.m) ∧
      ∀ q, q.Prime → (∃ t < (entAt L i).2.tailStart, q ∣ (entAt L i).2.lab t) →
        ¬ (r : ℤ) ∣ PathSpec.coefIn h (entAt L i).2 q (Finset.Ico 0 (entAt L i).2.tailStart) :=
    fun i hi => (PathSpec.primitive_tail_prime h hsq hDS hD0 hbin (hV i hi) (hP i hi) hh
      (hhS _ (hV i hi).2.2.2.2.1) (hLS _ (hV i hi).2.2.2.2.1)).2
  choose! tp htp1 _htp2 htp3 htp4 htp5 htp6 using htail
  have hTm : ∀ i ∈ W, (entAt L i).2.tailStart < (entAt L i).2.m := fun i hi => by
    have := PathSpec.tailStart_le (entAt L i).2; have := (hV i hi).1; omega
  -- coordinates of the primes of the witnesses
  have hcoord : ∀ i ∈ W, ∀ q ∈ (entAt L i).2.supp, ∃ j, tupF g j = q := by
    intro i hi q hq
    apply tupF_surj
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · have hp := bandSet_prime (hV i hi).2.2.2.2.1
      have e1 := listTuple_primeSlot (n := n) (k := k) (Lmax := Lmax) (extLab e) L i
      refine mem_tupSupp (e := g) (k := specSlot n k Lmax i (Fin.last Lmax)) ?_
      rw [hg, e1, hp.primeFactors]
      exact Finset.mem_singleton_self _
    · obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.1 hq'
      have ht' := Finset.mem_range.1 ht
      have htL : t < Lmax := lt_of_lt_of_le ht' (hV i hi).2.1
      refine mem_tupSupp (e := g) (k := specSlot n k Lmax i ⟨t, by omega⟩) ?_
      rw [hg, listTuple_specSlot _ _ i t htL, if_pos ht']
      exact hqt
  have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i₀, hi₀⟩ := hWne
  obtain ⟨j₀, -⟩ := hcoord i₀ hi₀ _ (Finset.mem_insert_self _ _)
  obtain ⟨jq, hjq⟩ := priv_choose W (fun i j => tupF g j = qc (entAt L i)) (fun _ => j₀)
    (fun i hi => hcoord i hi _ (hqc_supp _ (hWmem i hi).2))
  obtain ⟨jt, hjt⟩ := priv_choose W (fun i j => tupF g j = tp i) (fun _ => j₀)
    (fun i hi => hcoord i hi _ (priv_mem_supp (hTm i hi) (Nat.mem_primeFactors.2
      ⟨htp1 i hi, htp3 i hi, hD0 _ ((hV i hi).2.2.1 _ (hTm i hi))⟩)))
  obtain ⟨jp, hjp⟩ := priv_choose W (fun i j => tupF g j = (entAt L i).2.p) (fun _ => j₀)
    (fun i hi => hcoord i hi _ (Finset.mem_insert_self _ _))
  -- a nonfixed prime occurs at most once on the line
  have hline : ∀ i ∈ W, privAbs n (extLab e) (entAt L i).1 (qc (entAt L i)) true ∨
      privAbs n (extLab e) (entAt L i).1 (qc (entAt L i)) false := by
    intro i hi
    set q := qc (entAt L i)
    have hqW := (hWmem i hi).2
    have hqpr : q.Prime := by
      rcases Finset.mem_insert.1 (hqc_supp _ hqW) with h1 | h1
      · show (qc (entAt L i)).Prime
        rw [h1]; exact bandSet_prime (hV i hi).2.2.2.2.1
      · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 h1
        exact Nat.prime_of_mem_primeFactors ht
    have hocc : (occ n (extLab e) q).card ≤ 1 := by
      by_contra hc
      push Not at hc
      apply hqc_F _ hqW
      refine Finset.mem_filter.2 ⟨?_, Or.inr hc⟩
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (occ n (extLab e) q).card)
      obtain ⟨htn, hqt⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_biUnion.2 ⟨t, htn, Nat.mem_primeFactors.2
        ⟨hqpr, hqt, priv_extLab_ne hD0 e t⟩⟩
    have hatt := (mem_entrySet.1 (hWent i hi)).1
    by_cases h1 : ∀ t < (entAt L i).1, ¬ q ∣ extLab e t
    · left; simpa [privAbs] using h1
    · right
      simp only [privAbs, Bool.false_eq_true, ↓reduceIte]
      intro t₂ ht₂ ht₂n hq₂
      push Not at h1
      obtain ⟨t₁, ht₁, hq₁⟩ := h1
      have hne : t₁ ≠ t₂ := by omega
      exact hne (Finset.card_le_one.1 hocc t₁
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq₁⟩) t₂
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht₂n, hq₂⟩))
  let E := privEnc (k := k) (Lmax := Lmax) ε e L fun u => (hok u).1
  let d : PrivWD h B D E :=
    { W := W
      att := fun i => (entAt L i).1
      x := x
      q := fun i => qc (entAt L i)
      tp := tp
      jq := jq
      jt := jt
      jp := jp
      hjq := hjq
      hjt := hjt
      hjp := hjp
      att_le := fun i hi => (mem_entrySet.1 (hWent i hi)).1
      valid := hV
      qual := fun i hi => hx _ (hW₀L (hWmem i hi).2)
      q_supp := fun i hi => hqc_supp _ (hWmem i hi).2
      q_priv := fun i hi i' hi' hne => hqc_priv _ (hWmem i hi).2 _ (hWmem i' hi').2 fun h1 =>
        hne (Fin.ext (entAt_injOn (hWmem i' hi').1 (hWmem i hi).1 h1))
      q_line := hline
      tp_prime := htp1
      tp_dvd := htp3
      tp_abs := htp4
      tp_suf := htp5
      tp_pre := htp6
      hh := hh
      hph := fun i hi => hhS _ (hV i hi).2.2.2.2.1
      hpL := fun i hi => hLS _ (hV i hi).2.2.2.2.1
      hD0 := hD0 }
  exact d.fam_exists (K := K) (by show 5 * K ≤ W.card; rw [hcard, hW₀card]; exact hK5)

/-! ### Numerics -/

/-- The number of slots `N = n + 2t₀(L + 1)`. -/
def privN (B : ℝ) : ℕ := oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)

/-- The number of codes of one test: `2 (NJ)² (n + 1)² (2t₀)² (L + 1)³`. -/
def privBase (C₀ B : ℝ) : ℕ :=
  2 * (privN B * oaiJ C₀ B) ^ 2 * (oaiEll B + 1) ^ 2 * (2 * oaiT0 B) ^ 2 *
    (oaiSpecLen B + 1) ^ 3

/-- The description count `privBase^K`. -/
def privDmax (C₀ B : ℝ) : ℕ := privBase C₀ B ^ privK B

theorem priv_card_code_le {n k Lmax r R : ℕ} (hr : r ≤ R) :
    Fintype.card (PrivCode n k Lmax r) ≤ 2 * R ^ 2 * (n + 1) ^ 2 * k ^ 2 * (Lmax + 1) ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h1 : r * r ≤ R * R := Nat.mul_le_mul hr hr
  calc 2 * (r * (r * ((n + 1) * ((n + 1) * (k * ((Lmax + 1) * ((Lmax + 1) *
        (k * (Lmax + 1))))))))) = 2 * (r * r) * (n + 1) ^ 2 * k ^ 2 * (Lmax + 1) ^ 3 := by ring
    _ ≤ 2 * (R * R) * (n + 1) ^ 2 * k ^ 2 * (Lmax + 1) ^ 3 := by gcongr
    _ = 2 * R ^ 2 * (n + 1) ^ 2 * k ^ 2 * (Lmax + 1) ^ 3 := by ring

theorem priv_log_ge {B : ℝ} (hBe : Real.exp 1 ≤ B) : 1 ≤ Real.log B := by
  have := Real.log_le_log (Real.exp_pos 1) hBe
  rwa [Real.log_exp] at this

/-- `B^{2ε} ≤ K = ⌊t₀/5⌋ ≤ B`, since `t₀ ≥ B^{4ε} = (B^{2ε})²` and `B^{2ε} ≥ 6`. -/
theorem priv_K_bounds {B : ℝ} (hB1 : 1 ≤ B) (hyB : 6 ≤ B ^ (2 * oaiEps)) :
    B ^ (2 * oaiEps) ≤ privK B ∧ 0 < privK B ∧ (privK B : ℝ) ≤ B := by
  have hB0 : 0 < B := by linarith
  have hy2 : B ^ (4 * oaiEps) = (B ^ (2 * oaiEps)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; push_cast; ring
  have ht₀ge : (B ^ (2 * oaiEps)) ^ 2 ≤ (oaiT0 B : ℝ) := by rw [← hy2]; exact Nat.le_ceil _
  have ht₀le : (oaiT0 B : ℝ) ≤ 2 * B := by
    have h1 : (oaiT0 B : ℝ) < B ^ (4 * oaiEps) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (4 * oaiEps) ≤ B := by
      calc B ^ (4 * oaiEps) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
        _ = B := Real.rpow_one B
    linarith
  have hK5 : (oaiT0 B : ℝ) ≤ 5 * (privK B : ℝ) + 4 := by
    have h1 : oaiT0 B ≤ 5 * (oaiT0 B / 5) + 4 := by omega
    have h2 : ((oaiT0 B : ℕ) : ℝ) ≤ ((5 * (oaiT0 B / 5) + 4 : ℕ) : ℝ) := by exact_mod_cast h1
    unfold privK
    push_cast at h2
    linarith
  have hKy : B ^ (2 * oaiEps) ≤ privK B := by nlinarith
  refine ⟨hKy, ?_, ?_⟩
  · have h1 : (0 : ℝ) < privK B := lt_of_lt_of_le (by linarith) hKy
    exact_mod_cast h1
  · have h1 : 5 * privK B ≤ oaiT0 B := Nat.mul_div_le (oaiT0 B) 5
    have h2 : ((5 * privK B : ℕ) : ℝ) ≤ (oaiT0 B : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith

/-- `N ≤ 10 B²`. -/
theorem priv_N_le {B : ℝ} (hB1 : 1 ≤ B) : (privN B : ℝ) ≤ 10 * B ^ 2 := by
  have hB0 : 0 < B := by linarith
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast; have := Nat.floor_le hB0.le; linarith
  have hLmax : (oaiSpecLen B : ℝ) ≤ B := by
    have h1 : (oaiSpecLen B : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (1 - oaiRho) ≤ B ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have ht₀le : (oaiT0 B : ℝ) ≤ 2 * B := by
    have h1 : (oaiT0 B : ℝ) < B ^ (4 * oaiEps) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (4 * oaiEps) ≤ B := by
      calc B ^ (4 * oaiEps) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
        _ = B := Real.rpow_one B
    linarith
  unfold privN
  push_cast
  have h1 : 2 * (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) + 1) ≤ (4 * B) * (B + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  nlinarith

/-- `privBase ≤ 230400 B^{15} ≤ B^{20}`. -/
theorem priv_base_le {C₀ B : ℝ} (hC₀ : 1 ≤ C₀) (hB12 : 12 ≤ B) (hBC : C₀ + 1 ≤ B) :
    (privBase C₀ B : ℝ) ≤ B ^ 20 := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hLB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast; have := Nat.floor_le hB0.le; linarith
  have hLmax : (oaiSpecLen B : ℝ) ≤ B := by
    have h1 : (oaiSpecLen B : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (1 - oaiRho) ≤ B ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have ht₀le : (oaiT0 B : ℝ) ≤ 2 * B := by
    have h1 : (oaiT0 B : ℝ) < B ^ (4 * oaiEps) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (4 * oaiEps) ≤ B := by
      calc B ^ (4 * oaiEps) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
        _ = B := Real.rpow_one B
    linarith
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le (by linarith) hB1
  have hJB : (oaiJ C₀ B : ℝ) ≤ B ^ 2 := by
    have h1 : C₀ * Real.log B ≤ C₀ * B := mul_le_mul_of_nonneg_left hLB (by linarith)
    nlinarith
  have hNJ : (privN B : ℝ) * oaiJ C₀ B ≤ 10 * B ^ 4 := by
    calc (privN B : ℝ) * oaiJ C₀ B ≤ (10 * B ^ 2) * B ^ 2 :=
          mul_le_mul (priv_N_le hB1) hJB (Nat.cast_nonneg _) (by positivity)
      _ = 10 * B ^ 4 := by ring
  unfold privBase
  push_cast
  have e1 : (oaiEll B : ℝ) + 1 ≤ 3 * B := by linarith
  have e2 : 2 * (oaiT0 B : ℝ) ≤ 4 * B := by linarith
  have e3 : (oaiSpecLen B : ℝ) + 1 ≤ 2 * B := by linarith
  calc 2 * ((privN B : ℝ) * oaiJ C₀ B) ^ 2 * ((oaiEll B : ℝ) + 1) ^ 2 *
        (2 * (oaiT0 B : ℝ)) ^ 2 * ((oaiSpecLen B : ℝ) + 1) ^ 3
      ≤ 2 * (10 * B ^ 4) ^ 2 * (3 * B) ^ 2 * (4 * B) ^ 2 * (2 * B) ^ 3 := by gcongr
    _ = 230400 * B ^ 15 := by ring
    _ ≤ B ^ 20 := by
        have h1 : (230400 : ℝ) ≤ B ^ 5 := by
          calc (230400 : ℝ) ≤ 12 ^ 5 := by norm_num
            _ ≤ B ^ 5 := pow_le_pow_left₀ (by norm_num) hB12 5
        calc 230400 * B ^ 15 ≤ B ^ 5 * B ^ 15 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = B ^ 20 := by ring

/-- The description count: `privBase^K ≤ B^{20K} ≤ exp(20 B log B)`. -/
theorem priv_Dmax_le {C₀ B : ℝ} (hC₀ : 1 ≤ C₀) (hB12 : 12 ≤ B) (hBC : C₀ + 1 ≤ B)
    (hBe : Real.exp 1 ≤ B) (hKB : (privK B : ℝ) ≤ B) :
    ((privDmax C₀ B : ℕ) : ℝ) ≤ Real.exp ((C₀ + 20) * B * Real.log B ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hL1 := priv_log_ge hBe
  have hL0 : 0 ≤ Real.log B := by linarith
  unfold privDmax
  push_cast
  calc (privBase C₀ B : ℝ) ^ privK B ≤ (B ^ 20) ^ privK B :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (priv_base_le hC₀ hB12 hBC) _
    _ = B ^ (20 * privK B) := by rw [← pow_mul]
    _ = Real.exp (((20 * privK B : ℕ) : ℝ) * Real.log B) := classNum_pow_eq_exp_mul_log hB0 _
    _ ≤ Real.exp ((C₀ + 20) * B * Real.log B ^ 2) := by
        apply Real.exp_le_exp.2
        push_cast
        have h1 : (privK B : ℝ) * Real.log B ≤ B * Real.log B :=
          mul_le_mul_of_nonneg_right hKB hL0
        have h2 : Real.log B ≤ Real.log B ^ 2 := by nlinarith
        have h2' : B * Real.log B ≤ B * Real.log B ^ 2 := mul_le_mul_of_nonneg_left h2 hB0.le
        have h3 : 0 ≤ C₀ * (B * Real.log B ^ 2) := by positivity
        have e1 : ((20 : ℝ) * privK B) * Real.log B = 20 * ((privK B : ℝ) * Real.log B) := by
          ring
        have e2 : (C₀ + 20) * B * Real.log B ^ 2 =
            C₀ * (B * Real.log B ^ 2) + 20 * (B * Real.log B ^ 2) := by ring
        rw [e1, e2]
        linarith

/-- The logarithmic size: `log(2Nh e^{BJ} + 1) ≤ (J + 1) B ≤ (C₀ + 2) B log B`, since
`2Nh + 1 ≤ e^B`. -/
theorem priv_M_le (h : ℕ) {C₀ B : ℝ} (hC₀ : 1 ≤ C₀) (hB12 : 12 ≤ B)
    (hBh : 120 * (h : ℝ) + 6 ≤ B) (hBe : Real.exp 1 ≤ B) :
    0 ≤ privM (privN B) h (oaiJ C₀ B) B ∧
      privM (privN B) h (oaiJ C₀ B) B ≤ (C₀ + 20) * B * Real.log B := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hL1 := priv_log_ge hBe
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le (by linarith) hB1
  have hE1 : 1 ≤ Real.exp B ^ oaiJ C₀ B := one_le_pow₀ (Real.one_le_exp hB0.le)
  have hexp : 2 * (privN B : ℝ) * h + 1 ≤ Real.exp B := by
    have h1 := Real.pow_div_factorial_le_exp B hB0.le 3
    norm_num [Nat.factorial] at h1
    have h2 : 2 * (privN B : ℝ) * h ≤ 20 * B ^ 2 * h := by
      have := mul_le_mul_of_nonneg_right (priv_N_le hB1) hh0
      linarith
    have h3 : B ^ 2 * (20 * h + 1) ≤ B ^ 2 * (B / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have e1 : B ^ 2 * (B / 6) = B ^ 3 / 6 := by ring
    have e2 : B ^ 2 * (20 * (h : ℝ) + 1) = 20 * B ^ 2 * h + B ^ 2 := by ring
    linarith
  have hpos : 0 ≤ 2 * (privN B : ℝ) * h * Real.exp B ^ oaiJ C₀ B := by positivity
  have harg : 2 * (privN B : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1 ≤
      Real.exp B * Real.exp B ^ oaiJ C₀ B := by
    have := mul_le_mul_of_nonneg_right hexp (by linarith : (0 : ℝ) ≤ Real.exp B ^ oaiJ C₀ B)
    nlinarith
  have hlog : Real.log (Real.exp B * Real.exp B ^ oaiJ C₀ B) = ((oaiJ C₀ B : ℝ) + 1) * B := by
    rw [← pow_succ', Real.log_pow, Real.log_exp]; push_cast; ring
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  unfold privM
  calc Real.log (2 * (privN B : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1)
      ≤ Real.log (Real.exp B * Real.exp B ^ oaiJ C₀ B) := Real.log_le_log (by linarith) harg
    _ = ((oaiJ C₀ B : ℝ) + 1) * B := hlog
    _ ≤ (C₀ + 20) * B * Real.log B := by
        have h1 : (oaiJ C₀ B : ℝ) + 1 ≤ (C₀ + 2) * Real.log B := by nlinarith
        have h2 : ((oaiJ C₀ B : ℝ) + 1) * B ≤ (C₀ + 2) * Real.log B * B :=
          mul_le_mul_of_nonneg_right h1 hB0.le
        have h3 : 0 ≤ B * Real.log B := by positivity
        nlinarith

/-- The numerical inputs for large `B`: `B^{2ε} ≤ K`, `J ≥ 1`, `h, L < P₀ < p` for `p ∈ S`,
the description count and the logarithmic size. -/
theorem priv_numerics (h : ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    B ^ (2 * oaiEps) ≤ privK B ∧ 0 < privK B ∧ 1 ≤ oaiJ C₀ B ∧
      (∀ p ∈ bandSet B, h < p) ∧ (∀ p ∈ bandSet B, oaiSpecLen B < p) ∧
      ((privDmax C₀ B : ℕ) : ℝ) ≤ Real.exp ((C₀ + 20) * B * Real.log B ^ 2) ∧
      0 ≤ privM (privN B) h (oaiJ C₀ B) B ∧
      privM (privN B) h (oaiJ C₀ B) B ≤ (C₀ + 20) * B * Real.log B := by
  have hyt : Tendsto (fun B : ℝ => B ^ (2 * oaiEps)) atTop atTop :=
    tendsto_rpow_atTop (by unfold oaiEps; norm_num)
  filter_upwards [hyt.eventually_ge_atTop 6, gap_eventually_lt_oaiP0 h,
    eventually_ge_atTop (max (Real.exp 1) (max 12 (max (C₀ + 1) (120 * (h : ℝ) + 6))))]
    with B hyB hhP hB
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB12 : 12 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hBC : C₀ + 1 ≤ B :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
  have hBh : 120 * (h : ℝ) + 6 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hL1 := priv_log_ge hBe
  obtain ⟨hKy, hKpos, hKB⟩ := priv_K_bounds hB1 hyB
  have hJ1 : 1 ≤ oaiJ C₀ B := by
    have h1 : 0 < C₀ * Real.log B := by positivity
    have h2 : 1 ≤ ⌈C₀ * Real.log B⌉ := Int.one_le_ceil_iff.2 h1
    unfold oaiJ
    omega
  have hhS : ∀ p ∈ bandSet B, h < p := fun p hp => by
    have h1 := oaiP0_lt_of_mem_bandSet' hB1 hp
    exact_mod_cast hhP.trans h1
  have hLS : ∀ p ∈ bandSet B, oaiSpecLen B < p := fun p hp => by
    have h1 := oaiP0_lt_of_mem_bandSet' hB1 hp
    have h2 : (oaiSpecLen B : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
    have h3 : B ^ (1 - oaiRho) ≤ B ^ (1 - oaiEps) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho oaiEps; norm_num)
    have h4 : B ^ (1 - oaiEps) < oaiP0 B := by
      unfold oaiP0; linarith [Real.add_one_le_exp (B ^ (1 - oaiEps))]
    exact_mod_cast (show (oaiSpecLen B : ℝ) < p by linarith)
  obtain ⟨hM0, hM⟩ := priv_M_le h hC₀ hB12 hBh hBe
  exact ⟨hKy, hKpos, hJ1, hhS, hLS, priv_Dmax_le hC₀ hB12 hBC hBe hKB, hM0, hM⟩

/-! ### OAI Lemma 15.2 -/

/-- OAI Lemma 15.2 (constraints from private primes), in the form used by OAI Proposition 15.3:
for large `B`, every line with a list of the error class supplies `K ≥ B^{2ε}` triangular tests
(of logarithmic size `M ≤ C B log B`) from at most `exp(C B log² B)` descriptions, holding at the
encoded prime values of the line with the list. -/
theorem priv_class_data (h : ℕ) (hh : 1 ≤ h) (τ C₀ : ℝ) (hτ1 : 1 < τ) (hτ : τ < 2)
    (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ),
      IsAdmissibleFamily B τ C₀ H D →
      ∃ (K : ℕ) (M : ℝ) (ι : ℕ → Type)
        (Δ : ListStruct (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) → (r : ℕ) →
          (Fin (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) → Finset (Fin r)) → Finset (ι r))
        (tests : ListStruct (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) → (r : ℕ) →
          (Fin (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) → Finset (Fin r)) → ι r → ℕ →
            OAITest r)
        (Dmax : ℕ),
        0 ≤ M ∧ M ≤ C * B * Real.log B ∧ B ^ (2 * oaiEps) ≤ K ∧
        (Dmax : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2) ∧
        (∀ st r s, ∀ δ ∈ Δ st r s, OAITest.Triangular (tests st r s δ) K B M) ∧
        (∀ st r s, (Δ st r s).card ≤ Dmax) ∧
        (∀ (ε : Fin (oaiEll B) → Bool) (e : Fin (oaiEll B) → D) (L : Finset (ℕ × PathSpec)),
          L ⊆ entrySet h B (oaiEll B) (oaiSpecLen B) D → L.card ≤ 2 * oaiT0 B →
          ErrCls h B ε e L →
          ∃ δ ∈ Δ (listStruct (2 * oaiT0 B) (oaiSpecLen B) ε L)
              (tupR (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L))
              (tupShape (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L)),
            ∀ j < K, (tests (listStruct (2 * oaiT0 B) (oaiSpecLen B) ε L)
              (tupR (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L))
              (tupShape (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L))
              δ j).Holds
              (tupF (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L))) := by
  refine ⟨C₀ + 20, by linarith, ?_⟩
  filter_upwards [priv_numerics h C₀ hC₀, eventually_ge_atTop (0 : ℝ)] with B hnum hB0
  obtain ⟨hKB, hK, hJ1, hhS, hLS, hDmax, hM0, hM⟩ := hnum
  intro H D hD
  have hDok := labelsOK_of_admissible hD
  have hbin : ∀ d ∈ D, ∀ d' ∈ D, d < 2 * d' := by
    intro d hd d' hd'
    obtain ⟨hH1, -, hDp⟩ := hD
    have h1 := (hDp d hd).2.2.2.2.1
    have h2 := (hDp d' hd').2.2.2.1
    have h3 : (d : ℝ) < 2 * d' := by nlinarith
    exact_mod_cast h3
  refine ⟨privK B, privM (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) h (oaiJ C₀ B) B,
    fun r => Fin (privK B) → PrivCode (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) r,
    fun st r s => if r ≤ (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) * oaiJ C₀ B then
      (Finset.univ : Finset (Fin (privK B) → PrivCode (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B)
        r)).filter fun δ => OAITest.Triangular (privTests (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B)
          h (slotSgn st) s (privK B) hK δ) (privK B) B
          (privM (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) h (oaiJ C₀ B) B)
      else ∅,
    fun st r s δ => privTests (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) h (slotSgn st) s
      (privK B) hK δ,
    privDmax C₀ B, hM0, hM, hKB, hDmax, ?_, ?_, ?_⟩
  · intro st r s δ hδ
    dsimp only at hδ
    split_ifs at hδ with hr
    · exact (Finset.mem_filter.1 hδ).2
    · exact absurd hδ (Finset.notMem_empty _)
  · intro st r s
    dsimp only
    split_ifs with hr
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_left (priv_card_code_le hr) _
    · simp
  · intro ε e L hL hLk hcl
    obtain ⟨δ, hδ⟩ := priv_tests_exist h hDok hJ1 hbin (by omega) hhS hLS hK
      (Nat.mul_div_le (oaiT0 B) 5) ε e L hL hLk hcl
    have hok := priv_listTuple_ok h hDok hJ1 e hL (k := 2 * oaiT0 B)
    have hsJ : ∀ u, (tupShape (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L)
        u).card ≤ oaiJ C₀ B := fun u => by
      rw [card_tupShape]; exact (hok u).2
    obtain ⟨htri, hholds⟩ := priv_assemble h _ _ _ hB0 hsJ hK δ hδ
    refine ⟨δ, ?_, fun j _ => hholds j⟩
    have hr : tupR (listTuple (oaiEll B) (2 * oaiT0 B) (oaiSpecLen B) (extLab e) L) ≤
        (oaiEll B + 2 * oaiT0 B * (oaiSpecLen B + 1)) * oaiJ C₀ B :=
      tupR_le fun u => (hok u).2
    dsimp only
    rw [if_pos hr, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, htri⟩

end

end GelfondSarnak.Morphic
