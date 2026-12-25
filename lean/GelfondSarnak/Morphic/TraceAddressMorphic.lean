import GelfondSarnak.Morphic.PisotDigits
import GelfondSarnak.Morphic.IncidenceRecurrence
import GelfondSarnak.Pisot.TraceAddress
import GelfondSarnak.Pisot.TraceForm
import GelfondSarnak.Pisot.TraceAddressProof

/-!
# Theorem `c:trace-address`, "In particular" clause, for morphic words

Paper, Appendix C, proof of Theorem `c:trace-address`, last two paragraphs: "For
`τ(a) = p a' s`, the occurrence edge has cost `U_e(i) = |πτ^i(p)|`; a terminal choice
`0 ≤ b < |π(a')|` selects its output letter. Iterated subdivision identifies exactly the
position `b + ∑_i U_{e_i}(i)`. Every position lies in a sufficiently long nested prefix, and
every address gives its actual letter. Empty outputs simply have no terminal choice.
Condition (c:trace-criterion) is the recurrence `f` for every reachable scalar length
sequence beyond `i₀`. … the recurrence then gives `|πτ^i(a)| = Tr(c_a β^i)` for all `i ≥ i₀`.
Adding prefix coefficients proves (c:address-trace)."

`addressSystem P`: the occurrence edges `(a, j)` (`j < |σ(a)|`, target `σ(a)_j`) with cost
`|πσ^i(σ(a)_{<j})|`, terminal choices `0 ≤ b < |π(a)|`, label `π(a)_b`.
`MorphicPresentation.getD_tile_of_path` (iterated subdivision), `exists_path_of_lt`
(every position has an address), `exists_letter_trace` (exact eventual traces from
(c:trace-criterion)); `traceAddressPisot_of` derives `TraceAddressPisot` from the general
Theorem `c:trace-address` (`Pisot.TraceAddressTheorem`), which is proved
(`Pisot.traceAddressTheorem_holds`); hence `traceAddressPisot_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Pisot

/-- A list position inside a concatenation `l.flatMap f`: the block `j` containing `v`. -/
theorem exists_block_of_lt_flatMap {α γ : Type*} (f : α → List γ) :
    ∀ (l : List α) (v : ℕ), v < (l.flatMap f).length →
      ∃ (j : ℕ) (hj : j < l.length), ((l.take j).flatMap f).length ≤ v ∧
        v < ((l.take j).flatMap f).length + (f l[j]).length
  | [], v, h => by simp at h
  | a :: t, v, h => by
    by_cases hv : v < (f a).length
    · exact ⟨0, by simp, by simp, by simpa using hv⟩
    · push Not at hv
      have h' : v - (f a).length < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append] at h
        omega
      obtain ⟨j, hj, h1, h2⟩ := exists_block_of_lt_flatMap f t _ h'
      refine ⟨j + 1, by simpa using hj, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
      · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append,
          List.getElem_cons_succ]
        omega

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- The address system of a morphic presentation (proof of `c:trace-address`, "In
particular"): occurrence edges `(a, j)` from `a` to `σ(a)_j` with cost `|πσ^i(σ(a)_{<j})|`,
terminal choices `0 ≤ b < |π(a)|` with label `π(a)_b`. -/
def addressSystem : AddressSystem ℂ where
  V := P.Letter
  E := Σ a : P.Letter, Fin (P.subst a).length
  src e := e.1
  tgt e := (P.subst e.1)[(e.2 : ℕ)]
  start := P.start
  cost e i := ((((P.subst e.1).take e.2).flatMap (P.tile i)).length : ℤ)
  term a := Finset.Ico 0 ((P.out a).length : ℤ)
  label a b := (P.out a).getD b.toNat 0

theorem tile_zero' (a : P.Letter) : P.tile 0 a = P.out a := by
  simp [tile, letterIter]

/-- Iterated subdivision: an address `(l, y, b)` from `x` identifies the position
`b + ∑ U_{e_i}(i)` of `πσ^{|l|}(x)`, and its letter is `π(y)_b`. -/
theorem getD_tile_of_path : ∀ (l : List P.addressSystem.E) (x y : P.Letter) (b : ℤ),
    P.addressSystem.IsPathFrom x l y → b ∈ P.addressSystem.term y →
      0 ≤ b + P.addressSystem.pathValue l ∧
      b + P.addressSystem.pathValue l < (P.tile l.length x).length ∧
      (P.tile l.length x).getD (b + P.addressSystem.pathValue l).toNat 0 =
        P.addressSystem.label y b
  | [], x, y, b, hp, hb => by
    have hxy : x = y := hp
    subst hxy
    have hb' : 0 ≤ b ∧ b < ((P.out x).length : ℤ) := by simpa [addressSystem] using hb
    have hv : P.addressSystem.pathValue [] = 0 := rfl
    have hlen : ([] : List P.addressSystem.E).length = 0 := rfl
    rw [hv, add_zero, hlen, tile_zero']
    exact ⟨hb'.1, hb'.2, rfl⟩
  | e :: l, x, y, b, hp, hb => by
    obtain ⟨hsrc, hp'⟩ := hp
    obtain ⟨a, j⟩ := e
    have hax : a = x := hsrc
    subst hax
    obtain ⟨h0, h1, h2⟩ := getD_tile_of_path l _ y b hp' hb
    set x' := (P.subst a)[(j : ℕ)] with hx'
    have hsplit : P.subst a = (P.subst a).take j ++ x' :: (P.subst a).drop (j + 1) := by
      rw [hx', List.cons_getElem_drop_succ, List.take_append_drop]
    have htile : P.tile (l.length + 1) a = ((P.subst a).take j).flatMap (P.tile l.length) ++
        (P.tile l.length x' ++ ((P.subst a).drop (j + 1)).flatMap (P.tile l.length)) := by
      rw [tile_succ]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hcost : P.addressSystem.cost ⟨a, j⟩ l.length =
        ((((P.subst a).take j).flatMap (P.tile l.length)).length : ℤ) := rfl
    have hv : P.addressSystem.pathValue (⟨a, j⟩ :: l) =
        P.addressSystem.cost ⟨a, j⟩ l.length + P.addressSystem.pathValue l := rfl
    have hlen : (⟨a, j⟩ :: l : List P.addressSystem.E).length = l.length + 1 := rfl
    rw [hv, hlen, htile, hcost]
    have hx'' : P.addressSystem.tgt ⟨a, j⟩ = x' := rfl
    rw [hx''] at h1 h2
    set A := ((P.subst a).take j).flatMap (P.tile l.length)
    set p := b + P.addressSystem.pathValue l
    refine ⟨by omega, ?_, ?_⟩
    · simp only [List.length_append]
      push_cast
      omega
    · have hp : (b + ((A.length : ℤ) + P.addressSystem.pathValue l)).toNat =
          A.length + p.toNat := by omega
      rw [hp, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by omega)]
      exact h2

/-- Every position of `πσ^k(x)` has an address of length `k` from `x`. -/
theorem exists_path_of_lt : ∀ (k : ℕ) (x : P.Letter) (v : ℕ), v < (P.tile k x).length →
    ∃ (l : List P.addressSystem.E) (y : P.Letter) (b : ℤ), P.addressSystem.IsPathFrom x l y ∧
      l.length = k ∧ b ∈ P.addressSystem.term y ∧ (v : ℤ) = b + P.addressSystem.pathValue l
  | 0, x, v, hv => by
    rw [tile_zero'] at hv
    refine ⟨[], x, v, rfl, rfl, ?_, ?_⟩
    swap
    · show (v : ℤ) = v + 0
      rw [add_zero]
    simp only [addressSystem, Finset.mem_Ico]
    omega
  | k + 1, x, v, hv => by
    rw [tile_succ] at hv
    obtain ⟨j, hj, h1, h2⟩ := exists_block_of_lt_flatMap (P.tile k) (P.subst x) v hv
    set A := ((P.subst x).take j).flatMap (P.tile k)
    obtain ⟨l, y, b, hp, hl, hb, hv'⟩ :=
      exists_path_of_lt k ((P.subst x)[j]) (v - A.length) (by omega)
    refine ⟨⟨x, ⟨j, hj⟩⟩ :: l, y, b, ⟨rfl, hp⟩, ?_, hb, ?_⟩
    · show l.length + 1 = k + 1
      rw [hl]
    have hv0 : P.addressSystem.pathValue (⟨x, ⟨j, hj⟩⟩ :: l) =
        P.addressSystem.cost ⟨x, ⟨j, hj⟩⟩ l.length + P.addressSystem.pathValue l := rfl
    rw [hv0]
    have hcost : P.addressSystem.cost ⟨x, ⟨j, hj⟩⟩ l.length = (A.length : ℤ) := by
      rw [hl]; rfl
    rw [hcost]
    push_cast [Nat.cast_sub (show A.length ≤ v from h1)] at hv'
    omega

/-- Every address of `v` gives the letter `w(v)`. -/
theorem word_eq_label_of_address (v : ℕ) (l : List P.addressSystem.E) (y : P.Letter) (b : ℤ)
    (h : P.addressSystem.IsAddress v l y b) : P.addressSystem.label y b = P.word v := by
  obtain ⟨hp, hb, hv⟩ := h
  obtain ⟨_, h1, h2⟩ := P.getD_tile_of_path l P.start y b hp hb
  rw [← hv] at h1 h2
  have hlt : v < (P.outWord l.length).length := by rw [outWord_eq_tile]; exact_mod_cast h1
  rw [P.word_eq_getD hlt, outWord_eq_tile, ← h2]
  simp

/-- Every position `v ≥ 0` has an address. -/
theorem exists_address (v : ℕ) : ∃ l y b, P.addressSystem.IsAddress v l y b := by
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt v
  rw [outWord_eq_tile] at hk
  obtain ⟨l, y, b, hp, -, hb, hv⟩ := P.exists_path_of_lt k P.start v hk
  exact ⟨l, y, b, hp, hb, hv⟩

/-- The length relation gives the recurrence `f` for the tile lengths beyond `i₀`. -/
theorem tile_length_recurrence {f : Polynomial ℤ} {i0 : ℕ} (h : P.LengthRelation f i0)
    (a : P.Letter) (i : ℕ) (hi : i0 ≤ i) :
    ∑ k ∈ Finset.range (f.natDegree + 1), (f.coeff k : ℚ) * ((P.tile (i + k) a).length : ℚ) =
      0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 := congrArg (fun w => ((P.incidence ^ r).mulVec w) a) h
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, Pi.zero_apply] at h1
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum, Matrix.sum_mulVec,
    Finset.sum_apply] at h1
  have h2 : ∀ k ∈ Finset.range (f.natDegree + 1),
      ((P.incidence ^ r * (P.incidence ^ i0 * f.coeff k • P.incidence ^ k)).mulVec
        (P.tileLen 0)) a = f.coeff k * ((P.tile (i0 + r + k) a).length : ℤ) := by
    intro k _
    rw [mul_smul_comm, mul_smul_comm, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← pow_add, ← pow_add, ← tileLen_eq_pow_mulVec]
    simp only [tileLen]
    rw [show r + (i0 + k) = i0 + r + k by ring]
  rw [Finset.sum_congr rfl h2] at h1
  exact_mod_cast h1

/-- Proof of `c:trace-address`, last paragraph: under (c:trace-criterion) the tile lengths
have exact eventual traces `|πσ^i(a)| = Tr(c_a β^i)` for `i ≥ i₀`. -/
theorem exists_letter_trace {β : ℝ} [Fact (IsIntegral ℤ β)] (hβ0 : β ≠ 0) {i0 : ℕ}
    (h : P.LengthRelation (minpoly ℤ β) i0) :
    ∃ c : P.Letter → Fld β, ∀ a i, i0 ≤ i →
      ((P.tile i a).length : ℚ) = Algebra.trace ℚ (Fld β) (c a * gen β ^ i) := by
  have := fun a => exists_trace_coeff hβ0 (fun i => ((P.tile i a).length : ℚ)) i0
    (fun i hi => P.tile_length_recurrence h a i hi)
  choose c hc using this
  exact ⟨c, hc⟩

/-- Adding prefix coefficients: the cost of a concatenation has exact traces. -/
theorem flatMap_length_trace {β : ℝ} (c : P.Letter → Fld β) {i0 : ℕ}
    (hc : ∀ a i, i0 ≤ i →
      ((P.tile i a).length : ℚ) = Algebra.trace ℚ (Fld β) (c a * gen β ^ i))
    (L : List P.Letter) (i : ℕ) (hi : i0 ≤ i) :
    (((L.flatMap (P.tile i)).length : ℤ) : ℚ) =
      Algebra.trace ℚ (Fld β) ((L.map c).sum * gen β ^ i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, add_mul, map_add,
      ← hc a i hi, ← ih]
    push_cast
    ring

end MorphicPresentation

/-- Paper, Appendix C, Theorem `c:trace-address`, "In particular" clause, nonintegral
Pisot base: `TraceAddressPisot` from the main clause (`Pisot.TraceAddressTheorem`),
with the address system of occurrence edges (`MorphicPresentation.addressSystem`),
exact eventual traces from (c:trace-criterion) (`exists_letter_trace`) and prefix
coefficients (`flatMap_length_trace`). -/
theorem traceAddressPisot_of (hT : TraceAddressTheorem) : TraceAddressPisot := by
  intro P β hβ hnint i0 hrel
  have : Fact (IsIntegral ℤ β) := ⟨hβ.1⟩
  have hβ0 : β ≠ 0 := by linarith [hβ.2.1]
  obtain ⟨c, hc⟩ := P.exists_letter_trace hβ0 hrel
  let cE : P.addressSystem.E → Fld β := fun e => (((P.subst e.1).take e.2).map c).sum
  have hcost : ∀ e i, i0 ≤ i → ((P.addressSystem.cost e i : ℤ) : ℚ) =
      Algebra.trace ℚ (Fld β) (cE e * gen β ^ i) := fun e i hi =>
    P.flatMap_length_trace c hc _ i hi
  obtain ⟨m, hm, S, hS, M, o, hM⟩ := hT β hβ hnint ℂ P.addressSystem i0 cE hcost P.word
    P.exists_address (fun v l y b h => P.word_eq_label_of_address v l y b h)
  exact ⟨m, hm, S, hS, M, o, fun v K hv => hM v K hv⟩

/-- Paper, Appendix C, Theorem `c:trace-address`, "In particular" clause, nonintegral
Pisot base (`TraceAddressPisot`): from the main clause `Pisot.traceAddressTheorem_holds`
(finite carry automaton) and `traceAddressPisot_of`. -/
theorem traceAddressPisot_holds : TraceAddressPisot :=
  traceAddressPisot_of traceAddressTheorem_holds

end

end GelfondSarnak.Morphic
