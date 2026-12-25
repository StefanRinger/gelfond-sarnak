import GelfondSarnak.Morphic.IntegralMachine
import GelfondSarnak.Morphic.IncidenceRecurrence
import GelfondSarnak.Morphic.TileCovering

/-!
# `c:trace-address` in degree one (`TraceAddressInteger`)

Paper, Appendix C, Theorem `c:trace-address`, integral case `β = k ≥ 2`, `m = 1`, the
"In particular" clause: if the output-length column `u` satisfies `M^{i₀}(M − k)u = 0`,
a finite automaton reading the base-`k` digits of `n` returns the `n`-th letter of the
morphic word, and it ignores additional high zeros.

Proof in degree one. The length relation gives `L_{i₀+j}(a) = k^j L_{i₀}(a)` exactly
(`length_tile_add`). Cut every tile `U_{i₀+j}(a)` into `L_{i₀}(a)` consecutive units of
length `k^j`; then the unit `r` of `U_{i₀+j+1}(a)` consists of the units `rk, …, rk + k − 1`
of the concatenation `U_{i₀+j}(c₁) ⋯ U_{i₀+j}(c_m)`, `σ(a) = c₁ ⋯ c_m` (`getD_flatMap_units`).
This is a `k`-uniform substitution on the units, whose digit maps `g_d(a, r)` are read
off `σ(a)` (`unitStep`). Its high-first run from the unit `(a_*, 0)` on the digits of `n`
returns the unit containing position `n`, and the letter is read in `U_{i₀}` (`getD_tile_run`).
The low-first machine stores the composed transition map, with output its evaluation at
`(a_*, 0)` (as in the proof of `d:pisot-pair`); since `σ(a_*)` begins with `a_*`,
`g_0(a_*, 0) = (a_*, 0)` and high zeros are ignored.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-! ### Exact growth from the length relation -/

theorem tileLen_succ_of_lengthRelation {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) :
    P.tileLen (i0 + 1) = (k : ℤ) • P.tileLen i0 := by
  unfold LengthRelation at h
  rw [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero, ← pow_succ, ← tileLen_eq_pow_mulVec,
    ← tileLen_eq_pow_mulVec] at h
  exact h

theorem tileLen_add_of_lengthRelation {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (j : ℕ) :
    P.tileLen (i0 + j) = (k : ℤ) ^ j • P.tileLen i0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, tileLen_succ, ih, Matrix.mulVec_smul, ← tileLen_succ,
      P.tileLen_succ_of_lengthRelation h, smul_smul, pow_succ]

/-- `L_{i₀+j}(a) = k^j L_{i₀}(a)`. -/
theorem length_tile_add {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (j : ℕ) (a : P.Letter) :
    (P.tile (i0 + j) a).length = k ^ j * (P.tile i0 a).length := by
  have := congrFun (P.tileLen_add_of_lengthRelation h j) a
  simp only [tileLen, Pi.smul_apply, smul_eq_mul] at this
  exact_mod_cast this

/-! ### Units -/

/-- The units of `U_{i₀+j}(a)`: pairs `(a, r)` with `r < L_{i₀}(a)`. -/
abbrev TUnit (i0 : ℕ) : Type := Σ a : P.Letter, Fin (P.tile i0 a).length

/-- The units of the concatenation of the tiles of a list of letters. -/
def unitsOf (i0 : ℕ) (L : List P.Letter) : List (P.TUnit i0) :=
  L.flatMap fun c => (List.finRange (P.tile i0 c).length).map fun r => ⟨c, r⟩

theorem length_unitsOf (i0 : ℕ) (L : List P.Letter) :
    (P.unitsOf i0 L).length = (L.flatMap (P.tile i0)).length := by
  induction L with
  | nil => simp [unitsOf]
  | cons c L ih =>
    simp only [unitsOf, List.flatMap_cons, List.length_append, List.length_map,
      List.length_finRange] at ih ⊢
    rw [ih]

/-- Units of a concatenation: the unit `t` of `L` covers the positions `t k^j + n`,
`n < k^j`, of `U_{i₀+j}(c₁) ⋯ U_{i₀+j}(c_m)`. -/
theorem getD_flatMap_units {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (j : ℕ)
    (L : List P.Letter) (t : ℕ) (ht : t < (P.unitsOf i0 L).length) (n : ℕ) (hn : n < k ^ j) :
    (L.flatMap (P.tile (i0 + j))).getD (t * k ^ j + n) 0 =
      (P.tile (i0 + j) ((P.unitsOf i0 L)[t]).1).getD
        ((((P.unitsOf i0 L)[t]).2 : ℕ) * k ^ j + n) 0 := by
  induction L generalizing t with
  | nil => simp [unitsOf] at ht
  | cons c L ih =>
    have hc := P.length_tile_add h j c
    have e : P.unitsOf i0 (c :: L) =
        (List.finRange (P.tile i0 c).length).map (fun r => (⟨c, r⟩ : P.TUnit i0)) ++
          P.unitsOf i0 L := by
      simp [unitsOf]
    by_cases htc : t < (P.tile i0 c).length
    · have hlt : t < ((List.finRange (P.tile i0 c).length).map
          (fun r => (⟨c, r⟩ : P.TUnit i0))).length := by simpa using htc
      have hget : (P.unitsOf i0 (c :: L))[t] = ⟨c, ⟨t, htc⟩⟩ := by
        simp only [e]
        rw [List.getElem_append_left hlt]
        simp
      rw [hget, List.flatMap_cons]
      have hpos : t * k ^ j + n < (P.tile (i0 + j) c).length := by
        rw [hc]
        calc t * k ^ j + n < t * k ^ j + k ^ j := by omega
          _ = (t + 1) * k ^ j := by ring
          _ ≤ (P.tile i0 c).length * k ^ j := Nat.mul_le_mul_right _ htc
          _ = k ^ j * (P.tile i0 c).length := by ring
      rw [List.getD_append _ _ _ _ hpos]
    · push Not at htc
      have hlen : ((List.finRange (P.tile i0 c).length).map
          (fun r => (⟨c, r⟩ : P.TUnit i0))).length = (P.tile i0 c).length := by simp
      have ht' : t - (P.tile i0 c).length < (P.unitsOf i0 L).length := by
        have : (P.unitsOf i0 (c :: L)).length =
            (P.tile i0 c).length + (P.unitsOf i0 L).length := by
          rw [e, List.length_append, hlen]
        omega
      have hget : (P.unitsOf i0 (c :: L))[t] = (P.unitsOf i0 L)[t - (P.tile i0 c).length] := by
        simp only [e]
        rw [List.getElem_append_right (by rw [hlen]; exact htc)]
        simp only [hlen]
      rw [hget, List.flatMap_cons, List.getD_append_right]
      · rw [← ih _ ht', hc]
        congr 1
        have hmul : (t - (P.tile i0 c).length) * k ^ j + (P.tile i0 c).length * k ^ j =
            t * k ^ j := by
          rw [← add_mul, Nat.sub_add_cancel htc]
        rw [← hmul]
        ring_nf
        omega
      · rw [hc]
        calc k ^ j * (P.tile i0 c).length = (P.tile i0 c).length * k ^ j := by ring
          _ ≤ t * k ^ j := Nat.mul_le_mul_right _ htc
          _ ≤ t * k ^ j + n := Nat.le_add_right _ _

theorem length_unitsOf_subst {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (a : P.Letter) :
    (P.unitsOf i0 (P.subst a)).length = k * (P.tile i0 a).length := by
  rw [length_unitsOf, ← tile_succ, P.length_tile_add h 1 a, pow_one]

/-- The digit maps `g_d(a, r)` of the `k`-uniform substitution on units. -/
def unitStep {k i0 : ℕ} (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0)
    (d : Fin k) (u : P.TUnit i0) : P.TUnit i0 :=
  (P.unitsOf i0 (P.subst u.1))[(u.2 : ℕ) * k + d]'(by
    rw [P.length_unitsOf_subst h]
    have h1 := u.2.2
    have h2 := d.2
    calc (u.2 : ℕ) * k + d < (u.2 : ℕ) * k + k := by omega
      _ = ((u.2 : ℕ) + 1) * k := by ring
      _ ≤ (P.tile i0 u.1).length * k := Nat.mul_le_mul_right _ h1
      _ = k * (P.tile i0 u.1).length := by ring)

/-- The output letter of a unit, read in `U_{i₀}`. -/
def unitOut {i0 : ℕ} (u : P.TUnit i0) : ℂ := (P.tile i0 u.1)[(u.2 : ℕ)]

/-- The low-first machine storing the composed transition map. -/
def unitMachine {k i0 : ℕ} (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) :
    Automaton k (P.TUnit i0 → P.TUnit i0) where
  initial := id
  step d F := F ∘ P.unitStep h d

theorem unitMachine_run_append_single {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (w : List (Fin k))
    (d : Fin k) (F : P.TUnit i0 → P.TUnit i0) :
    (P.unitMachine h).run (w ++ [d]) F = (P.unitMachine h).run w F ∘ P.unitStep h d := by
  rw [Automaton.run_append]
  rfl

/-- The run of the unit machine on the digits of `n` (low first) evaluated at a unit `(a, r)`
returns the unit containing position `r k^j + n` of `U_{i₀+j}(a)`, `j` the number of
digits. -/
theorem getD_tile_run {k i0 : ℕ} (hk : 2 ≤ k)
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) (w : List (Fin k)) :
    ∀ u : P.TUnit i0,
      (P.tile (i0 + w.length) u.1).getD
          ((u.2 : ℕ) * k ^ w.length + Nat.ofDigits k (w.map Fin.val)) 0 =
        P.unitOut ((P.unitMachine h).run w id u) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro u
    simp only [List.length_nil, add_zero, pow_zero, mul_one, List.map_nil, Nat.ofDigits_nil,
      Automaton.run_nil, id, unitOut]
    exact List.getD_eq_getElem _ _ u.2.2
  | append_singleton w d ih =>
    intro u
    rw [P.unitMachine_run_append_single h, Function.comp_apply, ← ih (P.unitStep h d u)]
    have hw : Nat.ofDigits k (w.map Fin.val) < k ^ w.length := by
      have := Nat.ofDigits_lt_base_pow_length (b := k) (l := w.map Fin.val) (by omega)
        (fun x hx => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact y.2)
      simpa using this
    have hlen : (w ++ [d]).length = w.length + 1 := by simp
    have hval : Nat.ofDigits k ((w ++ [d]).map Fin.val) =
        Nat.ofDigits k (w.map Fin.val) + k ^ w.length * d := by
      rw [List.map_append, Nat.ofDigits_append]
      simp
    rw [hlen, hval, ← add_assoc, tile_succ]
    have ht : (u.2 : ℕ) * k + d < (P.unitsOf i0 (P.subst u.1)).length := by
      rw [P.length_unitsOf_subst h]
      have h1 := u.2.2
      have h2 := d.2
      calc (u.2 : ℕ) * k + d < (u.2 : ℕ) * k + k := by omega
        _ = ((u.2 : ℕ) + 1) * k := by ring
        _ ≤ (P.tile i0 u.1).length * k := Nat.mul_le_mul_right _ h1
        _ = k * (P.tile i0 u.1).length := by ring
    have hpos : (u.2 : ℕ) * k ^ (w.length + 1) +
        (Nat.ofDigits k (w.map Fin.val) + k ^ w.length * d) =
        ((u.2 : ℕ) * k + d) * k ^ w.length + Nat.ofDigits k (w.map Fin.val) := by
      ring
    rw [hpos, P.getD_flatMap_units h w.length (P.subst u.1) _ ht _ hw]
    rfl

/-- The starting unit `(a_*, 0)` exists: `L_{i₀}(a_*) > 0`. -/
theorem length_tile_start_pos {k i0 : ℕ}
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) :
    0 < (P.tile i0 P.start).length := by
  by_contra h0
  push Not at h0
  have hz : (P.tile i0 P.start).length = 0 := by omega
  obtain ⟨K, hK⟩ := P.exists_outWord_length_gt 0
  obtain ⟨t, ht⟩ := P.outWord_prefix (show K ≤ i0 + K by omega)
  have h1 := congrArg List.length ht
  rw [List.length_append, outWord_eq_tile P (i0 + K), P.length_tile_add h K, hz,
    mul_zero] at h1
  omega

/-- High zeros are ignored: `g_0(a_*, 0) = (a_*, 0)`. -/
theorem unitStep_zero_start {k i0 : ℕ} (hk : 2 ≤ k)
    (h : P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) :
    P.unitStep h ⟨0, by omega⟩ ⟨P.start, ⟨0, P.length_tile_start_pos h⟩⟩ =
      ⟨P.start, ⟨0, P.length_tile_start_pos h⟩⟩ := by
  have hpos := P.length_tile_start_pos h
  unfold unitStep
  have e : P.unitsOf i0 (P.subst P.start) =
      (List.finRange (P.tile i0 P.start).length).map (fun r => (⟨P.start, r⟩ : P.TUnit i0)) ++
        P.unitsOf i0 P.tail := by
    simp [unitsOf, P.subst_start]
  simp only [e, Fin.val_mk, zero_mul, add_zero]
  rw [List.getElem_append_left (by simpa using hpos)]
  simp

end MorphicPresentation

open MorphicPresentation in
/-- Paper, Appendix C, Theorem `c:trace-address`, integral case `β = k ≥ 2`, `m = 1`, "In
particular" clause: if `M^{i₀}(M − k)u = 0` for the output-length column `u`, a finite
automaton reading the base-`k` digits of `n` least significant first, and ignoring
additional high zeros, returns the `n`-th letter of the morphic word. The automaton is the
low-first machine of the `k`-uniform substitution on units of length `k^j` (`unitMachine`),
storing the composed transition map. -/
theorem traceAddressInteger_holds : TraceAddressInteger := by
  intro P k hk i0 h
  have hpos := P.length_tile_start_pos h
  set u₀ : P.TUnit i0 := ⟨P.start, ⟨0, hpos⟩⟩ with hu₀
  refine ⟨P.TUnit i0 → P.TUnit i0, inferInstance, inferInstance, P.unitMachine h,
    fun F => P.unitOut (F u₀), ?_, ?_⟩
  · intro w
    show P.unitOut ((P.unitMachine h).run (w ++ [⟨0, by omega⟩]) id u₀) =
      P.unitOut ((P.unitMachine h).run w id u₀)
    rw [P.unitMachine_run_append_single h, Function.comp_apply, P.unitStep_zero_start hk h]
  · intro n
    set L := lsdDigits hk n with hL
    have hval : Nat.ofDigits k (L.map Fin.val) = n := lsdDigits_value hk n
    have hlt : n < (P.outWord (i0 + L.length)).length := by
      rw [outWord_eq_tile, P.length_tile_add h, ← hval]
      have := Nat.ofDigits_lt_base_pow_length (b := k) (l := L.map Fin.val) (by omega)
        (fun x hx => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact y.2)
      rw [List.length_map] at this
      calc Nat.ofDigits k (L.map Fin.val) < k ^ L.length := this
        _ ≤ k ^ L.length * (P.tile i0 P.start).length := Nat.le_mul_of_pos_right _ hpos
    rw [P.word_eq_getD hlt, outWord_eq_tile]
    have key := P.getD_tile_run hk h L u₀
    have h0 : ((u₀.2 : ℕ)) = 0 := rfl
    rw [h0, zero_mul, zero_add, hval] at key
    rw [key]
    rfl

end

end GelfondSarnak.Morphic
