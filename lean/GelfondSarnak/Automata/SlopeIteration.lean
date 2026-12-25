import GelfondSarnak.Automata.SlopeFramed

/-!
# Iteration of the two-slope blocks

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Iteration": "For a good block the
loss is at least `q^{-(a+1)b}(|𝒫| - ‖∑_{ν∈𝒫} M_ν‖_op)` […] It is strictly positive by the
fixed-vector argument. All offsets in a block are integers in a finite range, as are the incoming
data. Take a common lower bound `g > 0` […] Let `m = ⌊(ℓ-⌊ℓ/2⌋)/b⌋` […] By iteration, including
the entry error and the leftover digits, `𝒜(B) ≪ Q^{-δ₀/2} + exp(-½g(m - ∑_j V_j))`."

Here there is exactly one label of slope `c` (the reference), so every block is good
(`V_j = 0`) and no offset moment is needed.

* `SlopeBlockGapAt`: the strict-gap property of `TwoSlopesBlockGap` for fixed frames, slopes and
  block length;
* `exists_slope_uniform_decay`: the strict gap gives a uniform loss `g > 0` per block
  for all incoming configurations and offsets, hence `exp(-g·#blocks)` for the iteration;
* `norm_slopeEntryAverage_minimal_le`: at a minimal configuration the entry average of
  `K` digits is at most `exp(-g⌊K/b⌋)`;
* `norm_slopeEntryAverage_le_reset_decay`: the full entry average of `ℓ` digits is at
  most the low reset error plus `exp(-g⌊(ℓ-⌊ℓ/2⌋)/b⌋)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance high] unitDecidableEqClassical

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- The strict-gap property of one block of `b` digits (the conclusion of `TwoSlopesBlockGap`
for fixed frames and slopes): for every incoming configuration and offset there is a nonempty
set of block inputs with one common next configuration whose left quotients generate a group
containing the carry kernel at the full reference vertex. -/
def SlopeBlockGapAt (hq : 2 ≤ q) (a c d b : ℕ) : Prop :=
  ∀ (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b)),
    ∃ P : Finset (CarryInput a (q ^ b)), P.Nonempty ∧
      ∃ target : F.SlopeBlockConfiguration F' a c d,
        (∀ ν ∈ P, F.slopeBlockStep F' hq c d b state β ν = target) ∧
        supportedMainKernel (F.carryKernel hq) (Finset.univ : CubeVertex a) ≤
          choiceComparisonGroup (fun ν : P => F.slopeBlockAction F' hq c d b state β ν.val)

/-- The exponential decay of the backward block iteration with loss `g` per block. -/
def SlopeBackwardDecay (hq : 2 ≤ q) (a c d b : ℕ) (g : ℝ) : Prop :=
  ∀ (ds : List (Fin (q ^ b)))
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a),
    (∀ t, ‖row t‖ ≤ 1) → ∀ t,
      ‖backwardRowIterate (F.slopeBlockUnitary F' hq c d b)
        (fun β state => F.slopeBlockStep F' hq c d b state β) ds row t‖ ≤
        Real.exp (-g * (ds.length : ℝ))

/-- Paper, proof of Lemma `b:two-slopes`, paragraphs "Entry and continuation" and "Iteration":
the strict gap of every block (common outgoing data, left quotients containing the carry kernel,
hence no common nonzero fixed vector on the centred space) gives one loss `g > 0`, uniform over
the finitely many incoming configurations and offsets; all blocks are good. -/
theorem exists_slope_uniform_decay {a c d b : ℕ} (hq : 2 ≤ q)
    (hgap : F.SlopeBlockGapAt F' hq a c d b) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ F.SlopeBackwardDecay F' hq a c d b g := by
  let _ : InnerProductSpace ℝ (F.FramedCenteredSpace (fun _ : Unit => F') hq a) :=
    InnerProductSpace.rclikeToReal ℂ _
  let _ : FiniteDimensional ℝ (F.FramedCenteredSpace (fun _ : Unit => F') hq a) :=
    FiniteDimensional.trans ℝ ℂ _
  obtain ⟨g, hg, -, hg1, hdecay⟩ := exists_uniform_backward_decay
    (F.slopeBlockUnitary F' hq c d b) (fun β state => F.slopeBlockStep F' hq c d b state β)
    (fun _ => True) 1 one_pos (by
      intro β _ state
      obtain ⟨P, hP, target, hout, hK⟩ := hgap state β
      refine ⟨P, hP, target, hout, ?_⟩
      intro x hfixed
      apply normalCentered_eq_zero_of_leftQuotients (F.framedControlL2 (fun _ : Unit => F') a)
        (F.framedControlKernel (fun _ : Unit => F') hq a)
        (fun ν : P => F.slopeBlockAction F' hq c d b state β ν.val) hK x
      intro r s
      have h := congrArg (fun y : F.FramedCenteredSpace (fun _ : Unit => F') hq a =>
        (y : EuclideanSpace ℂ (F.FramedControlStates (fun _ : Unit => F') a))) (hfixed r s)
      simpa only [slopeBlockUnitary, normalCenteredReal_apply_coe,
        normalCenteredReal_symm_apply_coe] using h)
  refine ⟨g, hg, hg1, fun ds row hrow t => ?_⟩
  have h := hdecay ds row hrow t
  have hcount : backwardGoodBlockCount (fun _ : Fin (q ^ b) => True) ds = ds.length := by
    simp [backwardGoodBlockCount]
  rwa [hcount] at h

/-- The entry average depends on its radix and length only through their values. -/
theorem slopeEntryAverage_congr {a R R' : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool)
    {length length' : ℕ} (hl : length = length') (hR : R = R')
    (state : F.SlopeConfiguration F' a c d) (β : Fin R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeEntryAverage F' hq c d centered length state β outgoing outgoing' =
      F.slopeEntryAverage F' hq c d centered length' state (Fin.cast hR β) outgoing outgoing' := by
  subst hl
  subst hR
  rfl

/-- The backward word operator has norm at most the bound of its rows. -/
theorem norm_slopeWordOperator_le {a R c d : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (β : Fin R)
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (B : ℝ) (hB : 0 ≤ B) (hrow : ∀ t, ‖row t‖ ≤ B) (state : F.SlopeBlockConfiguration F' a c d) :
    ‖F.slopeWordOperator F' hq c d length hR β row state‖ ≤ B :=
  blockRowAverage_norm_le _ _ _ B hB hrow

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Iteration": at a minimal configuration the
entry average of `K` digits is at most `exp(-g⌊K/b⌋)`; the leftover digits and the terminal rows
have norm at most one. -/
theorem norm_slopeEntryAverage_minimal_le {a c d b : ℕ} (hq : 2 ≤ q) {g : ℝ}
    (hdecay : F.SlopeBackwardDecay F' hq a c d b g) (centered : Bool) (K : ℕ)
    (upper : F.SlopeConfiguration F' a c d) (hmin : F.slopeMinimal F' upper) (β : Fin (q ^ K))
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    ‖F.slopeEntryAverage F' hq c d centered K upper β outgoing outgoing'‖ ≤
      Real.exp (-g * ((K / b : ℕ) : ℝ)) := by
  have hK : K = b * (K / b) + K % b := (Nat.div_add_mod K b).symm
  have hR : q ^ K = carryTreeModulus (q ^ b) (q ^ (K % b)) (K / b) := by
    rw [carryTreeModulus_base_power, ← hK]
  rw [F.slopeEntryAverage_congr F' hq c d centered hK hR,
    F.slopeEntryAverage_eq_framed F' hq centered _ upper hmin]
  refine (F.norm_slopeFramedEntryAverage_le_wordOperator F' hq c d centered _
    (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) (K % b))
      (K / b)) _ _ _ _ _).trans ?_
  rw [F.slopeWordOperator_eq_backwardRowIterate F' hq c d b (K % b) (K / b)]
  refine (hdecay _ _ (fun t => F.norm_slopeWordOperator_le F' hq (K % b) _ _ _ 1 zero_le_one
    (F.norm_slopeTerminalRow_le_one F' hq centered outgoing outgoing') t) _).trans_eq ?_
  rw [slopeOffsetBlocks_length]

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Iteration": "By iteration, including the
entry error and the leftover digits". The full entry average of `ℓ` digits at a reachable
configuration is at most the reset error of the low `⌊ℓ/2⌋` digits plus
`exp(-g⌊(ℓ-⌊ℓ/2⌋)/b⌋)`. -/
theorem norm_slopeEntryAverage_le_reset_decay {a c d b : ℕ} (hq : 2 ≤ q)
    (hc : Nat.Coprime c q) (hd : Nat.Coprime d q) {g : ℝ}
    (hdecay : F.SlopeBackwardDecay F' hq a c d b g) (centered : Bool) (ℓ : ℕ)
    (state : F.SlopeConfiguration F' a c d) (hreach : F.slopeReachable F' state)
    (β : Fin (q ^ ℓ)) (outgoing : Automaton.ImageState (S := S))
    (outgoing' : Automaton.ImageState (S := S')) :
    ‖F.slopeEntryAverage F' hq c d centered ℓ state β outgoing outgoing'‖ ≤
      F.slopeResetError F' a (ℓ / 2) + Real.exp (-g * (((ℓ - ℓ / 2) / b : ℕ) : ℝ)) := by
  have hl : ℓ = ℓ / 2 + (ℓ - ℓ / 2) := by omega
  have hR : q ^ ℓ = q ^ (ℓ / 2) * q ^ (ℓ - ℓ / 2) := by rw [← pow_add, ← hl]
  rw [F.slopeEntryAverage_congr F' hq c d centered hl hR]
  obtain ⟨p, hp⟩ : ∃ p, (finLowHighEquiv (q ^ (ℓ / 2)) (q ^ (ℓ - ℓ / 2))
      (pow_pos (by omega : 0 < q) (ℓ / 2))).symm p = Fin.cast hR β :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  rw [← hp]
  exact F.norm_slopeEntryAverage_join_le_reset F' hq hc hd centered (ℓ / 2) (ℓ - ℓ / 2) state
    hreach p.1 p.2 outgoing outgoing' (Real.exp_pos _).le
    (fun upper hmin => F.norm_slopeEntryAverage_minimal_le F' hq hdecay centered _ upper hmin
      p.2 outgoing outgoing')

end ResetFrame
end
end GelfondSarnak.Automata
