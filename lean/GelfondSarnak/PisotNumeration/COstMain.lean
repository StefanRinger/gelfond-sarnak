import GelfondSarnak.PisotNumeration.COstBlock
import GelfondSarnak.PisotNumeration.COstResidue
import GelfondSarnak.PisotNumeration.COstCellShape
import GelfondSarnak.PisotNumeration.COstMarkov
import GelfondSarnak.PisotNumeration.COstUniform
import GelfondSarnak.PisotNumeration.COstSquare
import GelfondSarnak.PisotNumeration.COstBoundary

/-!
# Ostrowski foundations: the proved statements

Proofs of the propositions of `COstStatement` that are established in the `COst*` files.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

/-- Paper: c:ostrowski-geometry. Existence and uniqueness of the Ostrowski expansion. -/
theorem cost_expansion_thm : COstExpansion := fun _ _ hb v => cost_expansion hb v

/-- Paper: c:ostrowski-detection, first sentence. -/
theorem cost_det_recurrence : COstDetRecurrence := fun _ _ hb =>
  ⟨fun j => ⟨cost_e_eq_sign j, cost_t_pos hb j⟩, rfl, cost_t_rec, cost_qt,
    cost_two_mul_q_le hb, cost_q_succ_le hb, fun l hl u => cost_dioph hb l hl u⟩

/-- Paper: c:ostrowski-detection, the words enumerate `[0, q_h)`. -/
theorem cost_det_words : COstDetWords := fun _ _ hb h => cost_words hb h

/-- Paper: c:ostrowski-detection, c:ostrowski-arcs: circle cells. -/
theorem cost_det_circle : COstDetCircle := fun _ _ hb =>
  ⟨cost_partition hb, fun _ _ hu => ⟨cost_prefixVal_lt hb _ _, fun _ hx => cost_refine hb hu hx⟩,
    cost_reads hb, cost_circDigit_alpha hb, fun h u _ => cost_J_length hb h u⟩

/-- Paper: c:ostrowski-floor. -/
theorem cost_det_floor : COstDetFloor := fun _ _ hb v => cost_floor hb v

/-- Paper: c:ostrowski-detection, `P_h(v) = L_h(αv)`. -/
theorem cost_det_torus_lift : COstDetTorusLift := fun _ _ _ h v => cost_torus_lift h v

/-- Paper: c:ostrowski-detection, the matrices `A_{h,h'}`. -/
theorem cost_det_matrix : COstDetMatrix := fun A =>
  ⟨3 * (A + 1), by positivity, fun _ hb _ _ hh => by
    obtain ⟨M, h1, h2⟩ := cost_matrix hb hh
    exact ⟨M, h1, fun i j => by simpa [mul_div_assoc] using h2 i j⟩⟩

/-- Paper: c:ostrowski-dual. -/
theorem cost_det_dual : COstDetDual := fun A =>
  ⟨1 / (8 * ((A : ℝ) + 1)), by positivity, fun _ hb h k hk hkq => cost_dual hb h k hk hkq⟩

/-- Paper: c:ostrowski-detection, the block estimate. -/
theorem cost_det_block : COstDetBlock := fun A =>
  ⟨2 * A * (A + 1) + 4, by positivity, fun _ hb k B U hUB x x' hag =>
    cost_block hb k B U hUB x x' hag⟩

/-- Paper: c:ostrowski-detection, the Markov chain under Haar measure. -/
theorem cost_det_markov : COstDetMarkov := fun _ _ hb => cost_markov hb

/-- Paper: c:ostrowski-cell, tiling of `𝕋²` and reading. -/
theorem cost_det_cell_tiling : COstDetCellTiling := fun _ _ hb _ _ hlo hloh =>
  cost_cell_tiling hb hlo hloh

/-- Paper: c:ostrowski-detection, perimeter, diameter, number of cells. -/
theorem cost_det_cell_shape : COstDetCellShape := fun A =>
  ⟨A + 7, by positivity, fun _ hb _ _ hlo hloh => cost_cell_shape hb hlo hloh⟩

/-- Paper: c:ostrowski-detection, squares under `L_h x` (error `δ/q_h`). -/
theorem cost_det_square : COstDetSquare := fun _ =>
  ⟨1, one_pos, fun _ hb h _ hδ0 hδ1 y => cost_square hb h hδ0 hδ1 y⟩

/-- Paper: c:ostrowski-detection, thickened cell boundaries have area `O((q_h/q_lo) δ)`. -/
theorem cost_det_cell_boundary : COstDetCellBoundary := fun A =>
  ⟨88 * (A + 7) + 1, by positivity, fun _ hb _ _ hlo hloh _ hδ0 => cost_cell_boundary hb hlo hloh hδ0⟩

/-- Paper: c:ostrowski-detection (Circle and two-torus detection), all parts. -/
theorem cost_detection : COstDetection :=
  ⟨cost_det_recurrence, cost_det_words, cost_det_circle, cost_det_markov, cost_det_floor,
    cost_det_torus_lift, cost_det_cell_tiling, cost_det_cell_shape, cost_det_cell_boundary,
    cost_det_square, cost_det_matrix, cost_det_dual, cost_det_block⟩

/-- Paper: c:ostrowski-resonance, the choice of `j₀, r_*, s_*`. -/
theorem cost_residue_choice_thm : COstResidueChoice := fun _ _ hb => cost_residue_choice hb

/-- Paper: c:ostrowski-resonance, `C` and `G_c` are finite arc readings. -/
theorem cost_residue_arcs_thm : COstResidueArcs := fun _ _ hb j₀ r s =>
  cost_residue_arcs hb j₀ r s

/-- Paper: c:ostrowski-residue-identity. -/
theorem cost_residue_identity_thm : COstResidueIdentity := fun _ _ hb _ _ _ hc v =>
  cost_residue_identity hb hc v

end GelfondSarnak.PisotNumeration.COst
