import GelfondSarnak.Automata.SlopeStates
import GelfondSarnak.Automata.LowResetWords

/-!
# Two-slope entry configurations and the digit form of the cube average

Paper, Appendix B, proof of Lemma `b:two-slopes`: "Decompose the `a+1` independent Haar inputs
as `(u_i + v_i)/Q` with independent uniform `u_i ∈ [0, Q) ∩ ℤ` […] On the grid every fractional
part is zero." The full cube average of the pair table is the average, over the integer inputs
`u₀, u₁, u₂ ∈ [0, Q)`, of the products of the entries at the four vertices for the two labels:
slope `c` (centred, offset `0`) and slope `d` (offset `β`), the words being those of
`e(u₀ + ∑_{i∈ω}u_i) + D`. All entries are real, so the cube conjugations disappear.

* `SlopeConfiguration`: tracked image/state pairs at every vertex for both labels, with carries;
* `slopeEntryCube`, `slopeEntryAverage`: the entry product and its average over a block of inputs;
* `gridCubeAverage_twoSlopeTable`: the grid cube average of the pair table is the
  entry average at the initial configuration (incoming pairs, carries zero), block `q^ℓ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- Tracked pairs at every vertex for the reference label (slope `c`) and the other label
(slope `d`), with their bounded carries. -/
abbrev SlopeConfiguration (_F : ResetFrame M) (_F' : ResetFrame M') (a c d : ℕ) :=
  (CubeVertex a → Automaton.ImageState (S := S)) × (CubeVertex a → Automaton.ImageState (S := S')) ×
    (CubeVertex a → SlopeCarry a c) × (CubeVertex a → SlopeCarry a d)

/-- The entry product of one block of inputs: the centred reference entries at slope `c`
(offset `0`) and the other entries at slope `d` (offset `β`), at all vertices. -/
def slopeEntryCube {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (length : ℕ)
    (state : F.SlopeConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) : ℂ :=
  (∏ ω, F.wordEntry hq true (state.1 ω) outgoing
    (fixedLSDWord (by omega) length
      (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω))) *
    ∏ ω, F'.wordEntry hq centered (state.2.1 ω) outgoing'
      (fixedLSDWord (by omega) length
        (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω))

/-- The average of the entry product over one block of inputs. -/
def slopeEntryAverage {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (length : ℕ)
    (state : F.SlopeConfiguration F' a c d) (β : Fin R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ choice, F.slopeEntryCube F' hq c d centered length state β choice outgoing outgoing'

theorem norm_slopeEntryCube_le_one {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool)
    (length : ℕ) (state : F.SlopeConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    ‖F.slopeEntryCube F' hq c d centered length state β choice outgoing outgoing'‖ ≤ 1 := by
  unfold slopeEntryCube
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∏ ω, ‖F.wordEntry hq true (state.1 ω) outgoing
      (fixedLSDWord (by omega) length
        (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => F.norm_wordEntry_le_one hq _ _ _ _)
  have h2 : ∏ ω, ‖F'.wordEntry hq centered (state.2.1 ω) outgoing'
      (fixedLSDWord (by omega) length
        (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => F'.norm_wordEntry_le_one hq _ _ _ _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The initial configuration: the incoming pairs at every vertex, all carries zero. -/
def slopeInitial (a c d : ℕ) (incoming : Automaton.ImageState (S := S))
    (incoming' : Automaton.ImageState (S := S')) : F.SlopeConfiguration F' a c d :=
  (fun _ => incoming, fun _ => incoming', fun _ => 0, fun _ => 0)

end ResetFrame

/-- The integer inputs of the grid cube: `(u₀, (u₁, u₂))` from the grid coordinates
`(z, (x, t))` of `doubledFunctionCube`, with `u₀ = x`, `u₁ = t`, `u₂ = z 0`. -/
def gridCubeInputEquiv (Q : ℕ) [NeZero Q] :
    (Fin 1 → ZMod Q) × (ZMod Q × ZMod Q) ≃ CarryInput 2 Q where
  toFun p := ((ZMod.finEquiv Q).symm p.2.1,
    fun i => (ZMod.finEquiv Q).symm ((Fin.cons p.2.2 p.1 : Fin 2 → ZMod Q) i))
  invFun u := (fun _ => ZMod.finEquiv Q (u.2 1), (ZMod.finEquiv Q u.1, ZMod.finEquiv Q (u.2 0)))
  left_inv p := by
    obtain ⟨z, x, t⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      fin_cases i
      simp
    · simp
    · simp
  right_inv u := by
    obtain ⟨x, w⟩ := u
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      fin_cases i <;> simp

theorem zmod_val_slope {Q : ℕ} [NeZero Q] (e : ℕ) (x : ZMod Q) {a : ℕ} (w : Fin a → ZMod Q)
    (ω : CubeVertex a) (β : ZMod Q) :
    ((e : ZMod Q) * (x + ∑ i ∈ ω, w i) + β).val =
      (e * (x.val + ∑ i ∈ ω, (w i).val) + β.val) % Q := by
  rw [← ZMod.val_natCast]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]

variable {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper, proof of `b:two-slopes` (grid): the full cube average of the pair table is the
entry average over integer inputs `u ∈ [0, q^ℓ)³` at the initial configuration. -/
theorem gridCubeAverage_twoSlopeTable (c d length : ℕ) [NeZero (q ^ length)] (centered : Bool)
    (parity : ℕ) (incoming outgoing incoming' outgoing' : Automaton.ImageState (S := S))
    (β : ZMod (q ^ length)) :
    gridCubeAverage (twoSlopeTable hq M c d length centered parity incoming outgoing incoming'
        outgoing' β) =
      (M.resetFrame (by omega)).slopeEntryAverage (M.resetFrame (by omega)) hq c d centered
        length ((M.resetFrame (by omega)).slopeInitial (M.resetFrame (by omega)) 2 c d incoming
          incoming') ((ZMod.finEquiv (q ^ length)).symm β) outgoing outgoing' := by
  set F := M.resetFrame (by omega) with hF
  unfold gridCubeAverage ResetFrame.slopeEntryAverage
  have hcard : (Fintype.card (CarryInput 2 (q ^ length)) : ℂ) = ((q ^ length : ℕ) : ℂ) ^ 3 := by
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv (gridCubeInputEquiv (q ^ length)) _ _ fun p => ?_
  obtain ⟨z, x, t⟩ := p
  unfold doubledFunctionCube functionCube ResetFrame.slopeEntryCube
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  unfold twoSlopeTable
  rw [F.windowEntryTable_eq_wordEntry, F.windowEntryTable_eq_wordEntry, Local.conjugatePow_mul,
    F.conjugatePow_wordEntry, F.conjugatePow_wordEntry]
  simp only [gridCubeInputEquiv, Equiv.coe_fn_mk, ResetFrame.slopeInitial, zmod_finEquiv_symm_val,
    Fin.val_zero]
  congr 1
  · congr 1
    apply fixedLSDWord_congr
    have h := zmod_val_slope c x (Fin.cons t z : Fin 2 → ZMod (q ^ length)) ω 0
    rw [add_zero, ZMod.val_zero, add_zero] at h
    rw [h, Nat.mod_mod]
    unfold slopeTotal
    simp
  · congr 1
    apply fixedLSDWord_congr
    rw [zmod_val_slope d x (Fin.cons t z : Fin 2 → ZMod (q ^ length)) ω β, Nat.mod_mod]
    unfold slopeTotal
    simp

end

end GelfondSarnak.Automata
