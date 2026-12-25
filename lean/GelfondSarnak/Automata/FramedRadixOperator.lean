import GelfondSarnak.Automata.FramedRadixComposition
import GelfondSarnak.Automata.FramedCenteredProduct

/-!
# Exact radix composition of the actual backward row operator

The full finite sum is reindexed by the literal low/high input
equivalence. The actual image/carry transition and cocycle identities
identify it with two successive normalized backward averages.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Actual restricted inverse transitions compose in backward order. -/
theorem normalCenteredReal_mul_symm {G E : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : G →* E ≃ₗᵢ[ℂ] E) (K : Subgroup G) [K.Normal]
    (g h : G) (x : normalCenteredSpace U K) :
    (normalCenteredReal U K (g * h)).symm x =
      (normalCenteredReal U K h).symm ((normalCenteredReal U K g).symm x) := by
  apply Subtype.ext
  simp only [normalCenteredReal_symm_apply_coe, map_mul]
  rfl

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual normalized backward average of a whole literal word window. -/
def framedWordOperator {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (offset : O → Fin R)
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (state : F.FramedControlConfiguration Ff a) : F.FramedCenteredSpace Ff hq a :=
  blockRowAverage
    (fun choice => normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
      (F.framedWordAction Ff hq length state offset choice))
    (F.framedWordConfiguration Ff hq length hR state offset) row

/-- Paper: b:finite-window. An arbitrary upper remainder window
has norm at most one on the actual centered rows. -/
theorem norm_framedWordOperator_le {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (offset : O → Fin R)
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (B : ℝ) (hB : 0 ≤ B) (hrow : ∀ state, ‖row state‖ ≤ B)
    (state : F.FramedControlConfiguration Ff a) :
    ‖F.framedWordOperator Ff hq length hR offset row state‖ ≤ B :=
  blockRowAverage_norm_le _ _ _ B hB hrow

/-- Paper: b:finite-window. The actual radix word operator at a
complete block is the backward step with the proved strict loss. -/
theorem framedWordOperator_block {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)
    (hq : 2 ≤ q) (b : ℕ) (offset : O → Fin (q ^ b))
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (state : F.FramedControlConfiguration Ff a) :
    F.framedWordOperator Ff hq b (pow_pos (by omega : 0 < q) b) offset row state =
      backwardRowStep (geometry.actualBlockUnitary Ff hq b)
        (fun d state => F.framedConfigurationStep Ff hq b state d) offset row state := rfl

/-- Paper: b:finite-window. The actual full normalized finite
window operator equals the low operator followed by the actual upper
operator. Every numerical input, all carries and all images remain. -/
theorem framedWordOperator_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
    (state : F.FramedControlConfiguration Ff a) :
    F.framedWordOperator Ff hq (l + k)
      (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k))
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      F.framedWordOperator Ff hq l (pow_pos (by omega : 0 < q) l) d
        (F.framedWordOperator Ff hq k (pow_pos (by omega : 0 < q) k) D row) state := by
  unfold framedWordOperator blockRowAverage
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice =>
      (normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
        (F.framedWordAction Ff hq (l + k) state
          (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice)).symm
        (row (F.framedWordConfiguration Ff hq (l + k)
          (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
          (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice)))]
  rw [Fintype.sum_prod_type]
  change _ • (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    (normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
      (F.framedWordAction Ff hq (l + k) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v))).symm
      (row (F.framedWordConfiguration Ff hq (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v)))) = _
  simp_rw [F.framedWordConfiguration_join, F.framedWordAction_join,
    normalCenteredReal_mul_symm]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [map_smul, map_sum, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]

end ResetFrame
end
end GelfondSarnak.Automata
