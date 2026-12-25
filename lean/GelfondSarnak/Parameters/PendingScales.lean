module

public import GelfondSarnak.Parameters.ProcessingScales
public import GelfondSarnak.Parameters.FinalTreeValues

@[expose] public section

/-! # The actual pending-coordinate exponents at every processing record -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Parameters
open Targets

/-- Paper: b:sp-aff. The deterministic leaf exponent obeys every
original internal contraction budget, including the factor-five majorant. -/
theorem leaf_scale_pending_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    {j : ℕ} (hj : (parameterTree fixed).processed.length < j)
    (hjmax : j ≤ (parameterTree fixed).created.length) :
    5 * treeNodeScale fixed j ≤ r.gamma fixed / (200 * (shape.degree : ℝ)) := by
  have hlen := congrArg List.length (parameterTree_queue_partition fixed)
  simp only [QueuePartition, List.length_append, List.length_map] at hlen
  let e := j - (parameterTree fixed).processed.length - 1
  have he : e < leafCount fixed := by unfold e leafCount; omega
  have hgamma := nonlinearEpsilon_gamma_budget fixed (minimumGamma_le_record fixed hr)
  have heps : localEpsilon fixed = nonlinearEpsilon fixed := by simp only [localEpsilon, if_neg (by omega : shape.degree ≠ 1)]
  rw [← heps] at hgamma
  have hE := leafExponent_antitone shape.degree_pos (leafCount fixed) (Nat.zero_le e)
  have hEreal : (leafExponent shape.degree (leafCount fixed) e : ℝ) ≤ leafExponent shape.degree (leafCount fixed) 0 := by exact_mod_cast hE
  have hproduct := mul_le_mul_of_nonneg_left hEreal (localEpsilon_pos fixed).le
  have hscale : 5 * treeNodeScale fixed j = localEpsilon fixed * leafExponent shape.degree (leafCount fixed) e := by
    rw [treeNodeScale, dif_neg (by omega : j ≠ 0), dif_neg (by omega : ¬ j ≤ (parameterTree fixed).processed.length),
      leafExponent_eq_ten_difference _ _ he]
    dsimp only [e]
    push_cast
    ring
  rw [hscale]
  apply (hproduct.trans hgamma).trans
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  exact div_le_div_of_nonneg_left (r.gamma_pos fixed).le (by positivity)
    (by nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)])

/-- Paper: b:sp-aff. A pending internal node lies later in the
actual processing order and therefore fits the current formal-input budget. -/
theorem internal_scale_pending_budget {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    {j : ℕ} (hj : r.node.creation < j) (hjmax : j ≤ (parameterTree fixed).processed.length) :
    5 * treeNodeScale fixed j ≤ r.gamma fixed / (200 * (shape.degree : ℝ)) := by
  let i : Fin (parameterTree fixed).processed.length := ⟨j - 1, by omega⟩
  let s := treeRecord fixed i
  have hsmem : s ∈ (parameterTree fixed).processed := List.get_mem _ _
  have hscreation : s.node.creation = j := by dsimp only [s]; rw [treeRecord_creation]; dsimp [i]; omega
  have hscale : treeNodeScale fixed j = s.nu := by rw [← hscreation, treeNodeScale_record fixed hsmem]
  have h := parameterTree_later_scale fixed hr hsmem (by omega)
  rw [hscale]
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  calc
    5 * s.nu ≤ 5 * (r.gamma fixed / (1000 * (shape.degree : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = r.gamma fixed / (200 * (shape.degree : ℝ) ^ 2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (r.gamma_pos fixed).le (by positivity)
      (by nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)])

/-- Paper: b:sp-aff.
Every entry of the actual stored pending list, whether internal or a
leaf, has the uniform exponent margin for the formal coefficient test. -/
theorem pending_scale_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    {j : ℕ} (hj : j ∈ r.pendingOther) :
    5 * treeNodeScale fixed j ≤ r.gamma fixed / (200 * (shape.degree : ℝ)) := by
  have hf := parameterTree_record_frontier fixed hr
  have hj' := hj
  rw [hf.2.1, List.mem_range'_1] at hj'
  have hbound : j ≤ (parameterTree fixed).created.length := by have := hf.2.2.1; omega
  by_cases hi : j ≤ (parameterTree fixed).processed.length
  · exact internal_scale_pending_budget fixed hr (by omega) hi
  · exact leaf_scale_pending_budget fixed hs hr (by omega) hbound

end GelfondSarnak.Parameters
