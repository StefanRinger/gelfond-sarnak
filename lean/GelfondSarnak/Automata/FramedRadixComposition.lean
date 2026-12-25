import GelfondSarnak.Automata.FramedWordComposition

/-!
# Exact composition of actual framed configurations and actions

One literal low input and one literal high input reproduce the full
tracked image/carry configuration. The corresponding transition array
is the high array multiplied by the low array, with the high array
evaluated at the actual intervening configuration.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:finite-window. Final bounded carries agree under the
same literal low/high joining used for the actual window words. -/
theorem carryQuotient_join_scalar {a R T : ℕ} (hR : 0 < R)
    (u : CarryInput a R) (v : CarryInput a T) (d : Fin R) (D : Fin T)
    (r : ℕ) (vertex : CubeVertex a) :
    carryQuotient (R * T) (joinCarryInput hR u v).1.val
      (fun i => ((joinCarryInput hR u v).2 i).val)
      ((finLowHighEquiv R T hR).symm (d, D)).val r vertex =
      carryQuotient T v.1.val (fun i => (v.2 i).val) D.val
        (carryQuotient R u.1.val (fun i => (u.2 i).val) d.val r vertex) vertex := by
  change carryTotal _ _ _ _ _ / (R * T) = _
  rw [carryTotal_join_scalar, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hR,
    Nat.div_eq_of_lt (carryRemainder_lt hR _ _ _ _ _), Nat.zero_add]
  rfl

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- Paper: b:finite-window. All actual images and carries compose
exactly through a low radix block and its upper remainder block. -/
theorem framedWordConfiguration_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (state : F.FramedControlConfiguration Ff a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    F.framedWordConfiguration Ff hq (l + k)
      (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      F.framedWordConfiguration Ff hq k (pow_pos (by omega : 0 < q) k)
        (F.framedWordConfiguration Ff hq l (pow_pos (by omega : 0 < q) l) state d u) D v := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hword (d : Fin (q ^ l)) (D : Fin (q ^ k)) (r : ℕ) (vertex : CubeVertex a) :=
    fixedLSDWord_join hq l k u v d D r vertex
  have hmain (r : ℕ) (vertex : CubeVertex a) := hword ⟨0, hR⟩ ⟨0, hT⟩ r vertex
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm
      (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  apply Prod.ext
  · funext vertex
    change F.act (state.1 vertex) _ = F.act (F.act (state.1 vertex) _) _
    rw [hmain, F.act_append]
    rfl
  · apply Prod.ext
    · funext o vertex
      change (Ff o).act (state.2.1 o vertex) _ =
        (Ff o).act ((Ff o).act (state.2.1 o vertex) _) _
      simp only [joinFramedOffsets]
      rw [hword, (Ff o).act_append]
      rfl
    · apply Prod.ext
      · funext vertex
        apply Fin.ext
        change carryQuotient (q ^ l * q ^ k) _ _ 0 _ vertex =
          carryQuotient (q ^ k) _ _ 0
            (carryQuotient (q ^ l) _ _ 0 _ vertex) vertex
        have h := carryQuotient_join_scalar hR u v ⟨0, hR⟩ ⟨0, hT⟩
          (state.2.2.1 vertex).val vertex
        simpa only [hz] using h
      · funext o vertex
        apply Fin.ext
        exact carryQuotient_join_scalar hR u v (d o) (D o) (state.2.2.2 o vertex).val vertex

/-- Paper: b:finite-window. The actual heterogeneous unitary
array composes in cocycle order through the actual intermediate
configuration; this is the array used by the backward operator. -/
theorem framedWordAction_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (state : F.FramedControlConfiguration Ff a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    F.framedWordAction Ff hq (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      F.framedWordAction Ff hq k
        (F.framedWordConfiguration Ff hq l (pow_pos (by omega : 0 < q) l) state d u) D v *
          F.framedWordAction Ff hq l state d u := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hword (d : Fin (q ^ l)) (D : Fin (q ^ k)) (r : ℕ) (vertex : CubeVertex a) :=
    fixedLSDWord_join hq l k u v d D r vertex
  have hmain (r : ℕ) (vertex : CubeVertex a) := hword ⟨0, hR⟩ ⟨0, hT⟩ r vertex
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm
      (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  apply Prod.ext
  · funext vertex
    change F.groupTransition (state.1 vertex) _ =
      F.groupTransition (F.act (state.1 vertex) _) _ * F.groupTransition (state.1 vertex) _
    dsimp only
    rw [hmain, F.groupTransition_append]
    rfl
  · funext o vertex
    change (Ff o).groupTransition (state.2.1 o vertex) _ =
      (Ff o).groupTransition ((Ff o).act (state.2.1 o vertex) _) _ *
        (Ff o).groupTransition (state.2.1 o vertex) _
    simp only [joinFramedOffsets]
    rw [hword, (Ff o).groupTransition_append]
    rfl

end ResetFrame
end
end GelfondSarnak.Automata
