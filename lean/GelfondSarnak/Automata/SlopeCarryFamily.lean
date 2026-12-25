import GelfondSarnak.Automata.SlopeImageFamily
import GelfondSarnak.Automata.CarryTupleRealization

/-!
# The carry families of the two-slope construction

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraphs "Comparison families" and
"Actual block inputs and common outgoing data": "The second kind of family, for `1 ≤ j < q` and
`σ ∈ G`, uses `[0]_2 z w_σ`, `[j]_2 z w_σ`, `P = 20 C_0`, `B_0 = A = Z - aP + 4C_0`, `P_i = P` and
again the flat choice." and "In the second kind of family exactly the full vertex has carry one,
because its ideal lower value is `Z + 4C_0` and every proper one is at most `Z - 16 C_0`. The flat
tuple never carries. The first two digits absorb the extra unit even for `j = q-1`."

* `ResetFrame.slopeMainSplit_of_lt`: the splitting of a family without carry into the control;
* `ResetFrame.slopeMainSplit_carry`: the splitting of a carry family (one unit at the full vertex);
* `ResetFrame.slope_carry_tuple_mem`: the carry tuple lies in the comparison group of the actual
  block inputs.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- A head ending at the distinguished image, followed by an identity loop, ends there too. -/
theorem act_head_res (head res : List (Fin q))
    (hhead : ∀ V : Image (M := M), F.act V head = F.baseImage) (hres : F.IsIdentityLoop res)
    (V : Image (M := M)) : F.act V (head ++ res) = F.baseImage := by
  rw [F.act_append, hhead, hres.1]

/-- Paper: b:two-slopes. Without a carry into the control, the reference value splits
into the low value and the control word. -/
theorem slopeMainSplit_of_lt {a : ℕ} (φ : SlopeFamily q a) {c k : ℕ} (carry : CubeVertex a → ℕ)
    (hexit : ∀ s (V : Image (M := M)), F.act V (φ.ctrl s) = F.baseImage)
    (hlt : ∀ f I, φ.low c k f I (carry I) < q ^ φ.ell) : F.SlopeMainSplit φ c k carry :=
  fun f s I => ⟨_, φ.ctrl s, φ.ctrl_length s, hlt f I, hexit s, rfl⟩

/-- The value of a carry control with one more unit. -/
theorem carryControl_res_value (hq : 2 ≤ q) (x : ℕ) (hx : x + 1 ≤ q) (loop res : List (Fin q)) :
    lsdWordValue (F.carryControlWord hq (x + 1) loop ++ res) =
      lsdWordValue (F.carryControlWord hq x loop ++ res) + 1 := by
  rw [lsdWordValue_append, lsdWordValue_append, F.carryControlWord_add_carry hq x 1 hx loop,
    F.carryControlWord_length, F.carryControlWord_length]
  ring

theorem carryControl_res_length (hq : 2 ≤ q) (x y : ℕ) (loop res : List (Fin q)) :
    (F.carryControlWord hq x loop ++ res).length = (F.carryControlWord hq y loop ++ res).length := by
  rw [List.length_append, List.length_append, F.carryControlWord_length, F.carryControlWord_length]

theorem select_digit_lt (j : ℕ) (hj : j + 1 ≤ q) (hq : 2 ≤ q) (s : Bool) :
    (if s then j else 0) + 1 ≤ q := by
  cases s <;> simp <;> omega

/-- Paper: b:two-slopes. The splitting of a carry family: at the active full vertex the
low value lies in `[Z, 2Z)` and the control receives one unit. -/
theorem slopeMainSplit_carry (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c k : ℕ}
    (carry : CubeVertex a → ℕ) (j : ℕ) (hj : j + 1 ≤ q) (loop : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (res : Bool → List (Fin q)) (hresloop : ∀ s, F.IsIdentityLoop (res s))
    (hctrl : ∀ s, φ.ctrl s = F.carryControlWord hq (if s then j else 0) loop ++ res s)
    (hfull : q ^ φ.ell ≤ φ.low c k false Finset.univ (carry Finset.univ) ∧
      φ.low c k false Finset.univ (carry Finset.univ) < 2 * q ^ φ.ell)
    (hother : ∀ f I, (f = true ∨ I ≠ Finset.univ) → φ.low c k f I (carry I) < q ^ φ.ell) :
    F.SlopeMainSplit φ c k carry := by
  intro f s I
  have hexit : ∀ x (V : Image (M := M)), F.act V (F.carryControlWord hq x loop ++ res s) =
      F.baseImage := fun x V =>
    F.act_head_res _ _ (fun V => F.carryControlWord_outgoing hq x loop hloop V) (hresloop s) V
  by_cases hfI : f = false ∧ I = Finset.univ
  · obtain ⟨rfl, rfl⟩ := hfI
    have hval := F.carryControl_res_value hq (if s then j else 0) (select_digit_lt (q := q) j hj hq s)
      loop (res s)
    refine ⟨φ.low c k false Finset.univ (carry Finset.univ) - q ^ φ.ell,
      F.carryControlWord hq ((if s then j else 0) + 1) loop ++ res s, ?_, by omega, hexit _, ?_⟩
    · rw [← φ.ctrl_length s, hctrl s]
      exact F.carryControl_res_length hq _ _ loop (res s)
    · rw [hval, ← hctrl s]
      change q ^ φ.ell * (φ.u s + 1) + _ = _
      rw [mul_add, mul_one]
      omega
  · have hor : f = true ∨ I ≠ Finset.univ := by
      rcases f with _ | _
      · exact Or.inr (fun h => hfI ⟨rfl, h⟩)
      · exact Or.inl rfl
    refine ⟨_, φ.ctrl s, φ.ctrl_length s, hother f I hor, ?_, rfl⟩
    intro V
    rw [hctrl s]
    exact hexit _ V

/-- Paper: b:two-slopes, b:finite-window. The carry tuple of a carry family (controls
`[0]_2 z w_σ`, `[j]_2 z w_σ` with appended identity loops) lies in the main part of the comparison
group of the actual block inputs; the other label cancels by the flat comparison. -/
theorem slope_carry_tuple_mem (hq : 2 ≤ q) {a : ℕ} (φ : SlopeFamily q a) {c d k b v ρ : ℕ}
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b))
    (hcut : F'.SlopeOtherCut φ c d k b v β.val ρ (fun I => (state.2.2.2 I).val))
    (hres : ∀ s, φ.u s % c = k) (hv : v < q ^ (F'.word.length + 1))
    (hinc : ∀ f i, φ.inc f i < q ^ b)
    (j : ℕ) (hj : j + 1 ≤ q) (loop : List (Fin q)) (hloop : F.act F.baseImage loop = F.baseImage)
    (res : Bool → List (Fin q)) (hresloop : ∀ s, F.IsIdentityLoop (res s))
    (hctrl : ∀ s, φ.ctrl s = F.carryControlWord hq (if s then j else 0) loop ++ res s)
    (hfull : q ^ φ.ell ≤ φ.low c k false Finset.univ (state.2.2.1 Finset.univ).val ∧
      φ.low c k false Finset.univ (state.2.2.1 Finset.univ).val < 2 * q ^ φ.ell)
    (hother : ∀ f I, (f = true ∨ I ≠ Finset.univ) →
      φ.low c k f I (state.2.2.1 I).val < q ^ φ.ell)
    {C : Type*} (actions : C → F.FramedControlGroup (fun _ : Unit => F') a)
    (select : Bool → Bool → C)
    (hsel : ∀ f s, actions (select f s) =
      F.slopeBlockAction F' hq c d b state β (φ.input hq c k b (F'.word.length + 1) v f s)) :
    F.carryVertexTuple hq j loop (slopePadding hq (F'.word.length + 1) (c * v)) state.1
      (fun I => fixedLSDWord (q := q) (by omega) φ.ell
        (φ.low c k false I (state.2.2.1 I).val - if I = Finset.univ then q ^ φ.ell else 0))
      (fun I => fixedLSDWord (q := q) (by omega) φ.ell (φ.low c k true I (state.2.2.1 I).val)) ∈
      mainChoiceComparisonGroup actions := by
  have hlead : ∀ s, φ.lead c k (q ^ (b - (F'.word.length + 1))) v s < q ^ b :=
    fun s => φ.lead_lt hq hcut.hc hcut.total hcut.hA hcut.hcl hcut.hk hv s
  apply F.carry_vertex_tuple_mem_choice_group hq actions select j loop
    (slopePadding hq (F'.word.length + 1) (c * v)) state.1
  · intro f s
    rw [hsel, F.slopeBlockAction_input F' hq φ state β f s (hlead s) (hinc f)]
    funext I
    show F.groupTransition (state.1 I) _ = F.groupTransition (state.1 I) _
    beta_reduce
    have hexit0 : ∀ x (V : Image (M := M)), F.act V (F.carryControlWord hq x loop) = F.baseImage :=
      fun x V => F.carryControlWord_outgoing hq x loop hloop V
    by_cases hfI : f = false ∧ I = Finset.univ
    · obtain ⟨rfl, rfl⟩ := hfI
      have hval := F.carryControl_res_value hq (if s then j else 0) (select_digit_lt (q := q) j hj hq s)
        loop (res s)
      have hlen' : (F.carryControlWord hq ((if s then j else 0) + 1) loop ++ res s).length =
          φ.len := by
        rw [← φ.ctrl_length s, hctrl s]
        exact F.carryControl_res_length hq _ _ loop (res s)
      have hsp := φ.main_split hq hcut.hc hcut.total s false (state.2.2.1 Finset.univ).val
        Finset.univ (hres s) (φ.low c k false Finset.univ (state.2.2.1 Finset.univ).val - q ^ φ.ell)
        (F.carryControlWord hq ((if s then j else 0) + 1) loop ++ res s) hlen' (by omega)
        (by
          rw [hval, ← hctrl s]
          change q ^ φ.ell * (φ.u s + 1) + _ = _
          rw [mul_add, mul_one]
          omega) (v := v)
      rw [hsp.1, (F.residue_control_congr (state.1 Finset.univ) _ _ (res s) _ (hexit0 _)
        (hresloop s)).1]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · have hor : f = true ∨ I ≠ Finset.univ := by
        rcases f with _ | _
        · exact Or.inr (fun h => hfI ⟨rfl, h⟩)
        · exact Or.inl rfl
      have hsp := φ.main_split hq hcut.hc hcut.total s f (state.2.2.1 I).val I (hres s)
        (φ.low c k f I (state.2.2.1 I).val) (φ.ctrl s) (φ.ctrl_length s) (hother f I hor) rfl
        (v := v)
      rw [hsp.1, hctrl s, (F.residue_control_congr (state.1 I) _ _ (res s) _ (hexit0 _)
        (hresloop s)).1]
      rcases f with _ | _
      · have hI : I ≠ Finset.univ := by simpa using hor
        simp only [Bool.false_eq_true, ↓reduceIte, hI, Nat.sub_zero, add_zero]
      · simp only [↓reduceIte, add_zero]
  · exact F.slope_foreign_flat_one F' hq φ state β hcut hv hinc actions select hsel

end ResetFrame

end

end GelfondSarnak.Automata
