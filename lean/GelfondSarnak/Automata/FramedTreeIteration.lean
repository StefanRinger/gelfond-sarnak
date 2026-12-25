import GelfondSarnak.Automata.FramedEntryCube

/-!
# The actual finite word operator is the complete backward block tree

The upper remainder is retained as an actual bounded continuation. The
lower complete blocks use exactly the unconditioned radix digits of the
offsets and the actual finite configuration transitions.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Actual low-to-high foreign offset blocks, for any finite index type. -/
def framedOffsetBlocks {O : Type*} {R : ℕ} (hR : 0 < R) (T : ℕ) :
    (m : ℕ) → (O → Fin (carryTreeModulus R T m)) → List (O → Fin R)
  | 0, _ => []
  | m + 1, D => (fun o => (finLowHighEquiv R (carryTreeModulus R T m) hR (D o)).1) ::
      framedOffsetBlocks hR T m
        (fun o => (finLowHighEquiv R (carryTreeModulus R T m) hR (D o)).2)

/-- The literal upper quotient offsets after all complete blocks. -/
def framedUpperOffsets {O : Type*} {R : ℕ} (hR : 0 < R) (T : ℕ) :
    (m : ℕ) → (O → Fin (carryTreeModulus R T m)) → O → Fin T
  | 0, D => D
  | m + 1, D => framedUpperOffsets hR T m
      (fun o => (finLowHighEquiv R (carryTreeModulus R T m) hR (D o)).2)

/-- Paper: b:finite-window. The exact recursive offset list is
the original list of consecutive radix digits, with no conditioning. -/
theorem framedOffsetBlocks_eq_ofFn {O : Type*} {R : ℕ} (hR : 0 < R) (T m : ℕ)
    (D : O → Fin (carryTreeModulus R T m)) :
    framedOffsetBlocks hR T m D = List.ofFn
      (fun h : Fin m => fun o => (⟨(D o).val / R ^ h.val % R, Nat.mod_lt _ hR⟩ : Fin R)) := by
  induction m with
  | zero => simp [framedOffsetBlocks]
  | succ m ih =>
      rw [framedOffsetBlocks, List.ofFn_succ, ih]
      apply congrArg₂ List.cons
      · funext o; apply Fin.ext; simp [finLowHighEquiv]
      · apply congrArg List.ofFn
        funext h o
        apply Fin.ext
        change (D o).val / R / R ^ h.val % R = (D o).val / R ^ (h.val + 1) % R
        rw [Nat.div_div_eq_div_mul, pow_succ']

/-- Paper: b:finite-window. The recursive numerical modulus is
exactly the base power of the complete blocks plus the remainder digits. -/
theorem carryTreeModulus_base_power {q : ℕ} (b k m : ℕ) :
    carryTreeModulus (q ^ b) (q ^ k) m = q ^ (b * m + k) := by
  rw [carryTreeModulus_eq, pow_add, pow_mul]

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- A radix composition with an explicitly identified upper base power. -/
theorem framedWordOperator_join_of_power {a T : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (hT : T = q ^ k) (hTpos : 0 < T)
    (d : O → Fin (q ^ l)) (D : O → Fin T)
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (state : F.FramedControlConfiguration Ff a) :
    F.framedWordOperator Ff hq (l + k)
      (Nat.mul_pos (pow_pos (by omega : 0 < q) l) hTpos)
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      F.framedWordOperator Ff hq l (pow_pos (by omega : 0 < q) l) d
        (F.framedWordOperator Ff hq k hTpos D row) state := by
  subst T
  exact F.framedWordOperator_join Ff hq l k d D row state

/-- Paper: b:finite-window. The complete actual finite word
operator is exactly the proved backward block iteration, with the
actual upper remainder operator as continuation. -/
theorem framedWordOperator_eq_backwardRowIterate {a : ℕ} {epsilon : ℝ}
    (geometry : F.ControlGeometry a epsilon) (hq : 2 ≤ q) (b k m : ℕ)
    (D : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m))
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (state : F.FramedControlConfiguration Ff a) :
    F.framedWordOperator Ff hq (b * m + k)
      (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
      D row state =
      backwardRowIterate (geometry.actualBlockUnitary Ff hq b)
        (fun offset state => F.framedConfigurationStep Ff hq b state offset)
        (framedOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D)
        (F.framedWordOperator Ff hq k (pow_pos (by omega : 0 < q) k)
          (framedUpperOffsets (pow_pos (by omega : 0 < q) b) (q ^ k) m D) row) state := by
  induction m generalizing state with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, framedOffsetBlocks, framedUpperOffsets,
      backwardRowIterate, carryTreeModulus]
  | succ m ih =>
      let hR : 0 < q ^ b := pow_pos (by omega) b
      let d := fun o => (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR (D o)).1
      let D' := fun o => (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR (D o)).2
      have hD : D = joinFramedOffsets hR d D' := by
        funext o
        exact ((finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR).symm_apply_apply (D o)).symm
      have hlength : b * (m + 1) + k = b + (b * m + k) := by ring
      rw [hlength]
      change F.framedWordOperator Ff hq (b + (b * m + k))
        (Nat.mul_pos hR (carryTreeModulus_pos hR (pow_pos (by omega : 0 < q) k) m)) D row state = _
      conv_lhs => rw [hD]
      rw [F.framedWordOperator_join_of_power Ff hq b (b * m + k)
        (carryTreeModulus_base_power b k m), F.framedWordOperator_block Ff geometry]
      change backwardRowStep _ _ d
        (F.framedWordOperator Ff hq (b * m + k) _ D' row) state =
          backwardRowStep _ _ d (backwardRowIterate _ _ (framedOffsetBlocks hR (q ^ k) m D')
            (F.framedWordOperator Ff hq k (pow_pos (by omega : 0 < q) k)
              (framedUpperOffsets hR (q ^ k) m D') row)) state
      congr 1
      funext state'
      exact ih D' state'

end ResetFrame
end
end GelfondSarnak.Automata
