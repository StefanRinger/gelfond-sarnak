import GelfondSarnak.Parameters.TreeCausalPlan
import GelfondSarnak.Parameters.CausalMetadata
import GelfondSarnak.Parameters.PendingScales
import GelfondSarnak.Parameters.ProcessingScales
import GelfondSarnak.Parameters.Epsilon
import GelfondSarnak.Local.TreeAncestry

/-!
# The fixed tree of c:upper-tree

Paper: c:upper-tree, "The tree". The finite tree of the paper is the integer-base parameter
tree `Parameters.parameterTree`, instantiated with one group, one base per pair
(group, family) (plus one unused base), `d |S| + 1` padded positions, heights shifted by one
(`heightScale = 1/2`, `windowLength = L_* + 2`) and the test power `υ / (10 d F)`, where
`F = R_{d,s} + 1`. With `λ = υ / (1000 d s)` the analytic returns use `κ' = λ / 2^s = F κ`,
so every contraction exponent of the returns dominates the subdivision exponent of the tree.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets
open scoped BigOperators

/-- The fixed parameters on which the tree depends. -/
structure CUpUPar where
  s : ℕ
  d : ℕ
  nS : ℕ
  ng : ℕ
  nfam : ℕ
  υ : ℝ
  Lstar : ℝ
  hs : 2 ≤ s
  hd : 1 ≤ d
  hυ : 0 < υ
  hυ1 : υ ≤ 1 / 10
  hL : 0 < Lstar

namespace CUpUPar

variable (p : CUpUPar)

/-- The factor `F = R_{d,s} + 1`. -/
def F : ℕ := Recurrence.returnExponent p.d p.s + 1

theorem F_pos : 0 < p.F := by unfold F; omega

/-- The shape of the tree. -/
def shape : LocalShape where
  degree := p.s
  degree_pos := by have := p.hs; omega
  twistDegree := 0
  groups := 1
  groups_one_or_two := Or.inl rfl
  baseCount := p.ng * p.nfam + 1
  baseCount_pos := by omega
  base := fun _ => 2
  base_ge_two := fun _ => le_rfl
  positionCount := fun _ => p.d * p.nS + 1
  positionCount_pos := fun _ => by omega

theorem testPower_pos : 0 < p.υ / (10 * p.d * p.F) := by
  have := p.hυ; have : (0 : ℝ) < p.F := by exact_mod_cast p.F_pos
  have : (1 : ℝ) ≤ p.d := by exact_mod_cast p.hd
  positivity

theorem testPower_le : p.υ / (10 * p.d * p.F) ≤ 1 / 10 := by
  have hF : (1 : ℝ) ≤ p.F := by exact_mod_cast p.F_pos
  have hd : (1 : ℝ) ≤ p.d := by exact_mod_cast p.hd
  have h1 : (1 : ℝ) ≤ 10 * p.d * p.F := by nlinarith
  calc p.υ / (10 * p.d * p.F) ≤ p.υ / 1 := div_le_div_of_nonneg_left p.hυ.le (by norm_num) h1
    _ = p.υ := div_one _
    _ ≤ 1 / 10 := p.hυ1

/-- The reference label (unused by the tree itself). -/
def ref : LocalLabel p.shape :=
  ((⟨0, Nat.one_pos⟩ : Fin 1), ⟨⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩⟩)

/-- The fixed data of the tree. -/
def fixed : LocalFixed p.shape where
  heightScale := fun _ => 1 / 2
  heightScale_pos := fun _ => by norm_num
  windowLength := p.Lstar + 2
  windowLength_large := fun _ => by linarith [p.hL]
  testPower := p.υ / (10 * p.d * p.F)
  testPower_pos := p.testPower_pos
  testPower_le := p.testPower_le
  reference := p.ref
  reference_last_group := rfl
  retained := {p.ref}
  reference_mem := Finset.mem_singleton_self _
  retained_group_base := fun l hl => by rw [Finset.mem_singleton.1 hl]; exact ⟨rfl, rfl⟩
  massBound := 1
  massBound_pos := one_pos
  badBound := 1
  badBound_pos := one_pos
  offsetBound := 1
  offsetBound_pos := one_pos

/-- The parameter `λ = υ / (1000 d s)` of the returns. -/
def lam : ℝ := p.υ / (1000 * p.d * p.s)

theorem sR : (2 : ℝ) ≤ p.s := by exact_mod_cast p.hs
theorem dR : (1 : ℝ) ≤ p.d := by exact_mod_cast p.hd

theorem lam_pos : 0 < p.lam := by
  have := p.hυ; have := p.sR; have := p.dR; unfold lam; positivity

/-- The return parameter is `F` times the tree parameter. -/
theorem lam_div : p.lam / 2 ^ p.s = p.F * p.fixed.kappa := by
  have hF : (0 : ℝ) < p.F := by exact_mod_cast p.F_pos
  have := p.sR; have := p.dR
  simp only [lam, LocalFixed.kappa, LocalFixed.lambdaStar, fixed, shape]
  field_simp
  ring

theorem lam_s_le : p.lam * p.s ≤ p.υ / 100 := by
  have := p.hυ; have := p.sR; have := p.dR
  have h : p.lam * p.s = p.υ / (1000 * p.d) := by unfold lam; field_simp
  rw [h]; apply div_le_div_of_nonneg_left p.hυ.le (by norm_num); nlinarith

theorem lam_s_le' : p.lam * p.s ≤ 1 / (1000 * p.d) := by
  have := p.hυ; have := p.sR; have := p.dR; have := p.hυ1
  have h : p.lam * p.s = p.υ / (1000 * p.d) := by unfold lam; field_simp
  rw [h]; apply div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem kappa_le_kappa' : p.fixed.kappa ≤ p.lam / 2 ^ p.s := by
  rw [p.lam_div]
  have hF : (1 : ℝ) ≤ p.F := by exact_mod_cast p.F_pos
  have hk := (kappa_pos p.fixed).le
  nlinarith

/-- The root contraction of the returns dominates the root contraction of the tree. -/
theorem rootGamma_le' : rootGamma p.fixed ≤ nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s := by
  have hk := kappa_pos p.fixed
  have hF : (0 : ℝ) < p.F := by exact_mod_cast p.F_pos
  rw [p.lam_div]
  unfold rootGamma nodeGamma
  change p.fixed.kappa * 1 / (1000 * ((Recurrence.returnExponent 1 p.s : ℝ) + 1)) ≤
    p.F * p.fixed.kappa * 1 / (1000 * ((Recurrence.returnExponent p.d p.s : ℝ) + 1))
  have hFe : (p.F : ℝ) = (Recurrence.returnExponent p.d p.s : ℝ) + 1 := by
    simp [F]
  rw [hFe]
  have h0 : (0 : ℝ) ≤ Recurrence.returnExponent 1 p.s := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ Recurrence.returnExponent p.d p.s := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hk.le (show (0 : ℝ) ≤ (Recurrence.returnExponent p.d p.s : ℝ) + 1
    by positivity)) h0]

/-- Any nonroot contraction of the returns dominates the tree contraction. -/
theorem nodeGamma_le' (ν : ℝ) (hν : 0 ≤ ν) (M k : ℕ) :
    nodeGamma p.fixed.kappa ν M k ≤ nodeGamma (p.lam / 2 ^ p.s) ν M k := by
  unfold nodeGamma
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right p.kappa_le_kappa' hν

/-! ## The tree and its indices -/

/-- The number of nonroot nodes; node `i` has creation number `i + 1`. -/
abbrev n : ℕ := (parameterTree p.fixed).created.length
/-- The number of nonroot internal nodes. -/
abbrev P : ℕ := (parameterTree p.fixed).processed.length
/-- The number of leaves. -/
abbrev K : ℕ := (parameterTree p.fixed).pending.length

theorem n_eq : p.n = p.P + p.K := by
  have hlen := congrArg List.length (parameterTree_queue_partition p.fixed)
  simp only [List.length_append, List.length_map] at hlen
  exact hlen.symm

theorem K_pos : 1 ≤ p.K := parameterTree_leaf_count_pos p.fixed

/-- The node with creation number `i + 1`. -/
abbrev nd (i : Fin p.n) : BandNode p.shape := treeNode p.fixed i

theorem nd_mem (i : Fin p.n) : p.nd i ∈ (parameterTree p.fixed).created := List.get_mem _ _

theorem nd_creation (i : Fin p.n) : (p.nd i).creation = i.val + 1 := treeNode_creation p.fixed i

/-- The parent creation number. -/
abbrev par (i : Fin p.n) : ℕ := (p.nd i).parent

theorem par_le (i : Fin p.n) : p.par i ≤ i.val := (treeCausalPlan p.fixed p.hs).parent_le i

theorem par_le_P (i : Fin p.n) : p.par i ≤ p.P :=
  parameterTree_parent_processed_bound p.fixed (p.nd_mem i)

/-- The record of an internal nonroot node. -/
def recd (i : Fin p.P) : ProcessingRecord p.shape := treeRecord p.fixed i

theorem recd_mem (i : Fin p.P) : p.recd i ∈ (parameterTree p.fixed).processed := List.get_mem _ _

theorem recd_creation (i : Fin p.P) : (p.recd i).node.creation = i.val + 1 :=
  treeRecord_creation p.fixed i

theorem P_le_n : p.P ≤ p.n := by rw [p.n_eq]; omega

/-- A record index as a node index. -/
def recNode (i : Fin p.P) : Fin p.n := ⟨i.val, by have := p.P_le_n; omega⟩

theorem recd_node (i : Fin p.P) : (p.recd i).node = p.nd (p.recNode i) := by
  apply created_node_eq_of_creation_eq p.fixed (processed_node_created p.fixed (p.recd_mem i))
    (p.nd_mem _)
  rw [p.recd_creation, p.nd_creation]; rfl

/-- The record of a positive parent creation number. -/
theorem parent_record (i : Fin p.n) (hp : p.par i ≠ 0) :
    ∃ u : Fin p.P, u.val + 1 = p.par i ∧ (p.nd i).parentGamma = (p.recd u).gamma p.fixed ∧
      (p.nd i).order = (p.recd u).node.order - 1 ∧
      (p.recd u).node.band.lower ≤ (p.nd i).band.lower ∧
      (p.nd i).band.upper ≤ (p.recd u).node.band.upper ∧
      (p.nd i).base = (p.recd u).node.base := by
  have hs := parentRecord_spec p.fixed (p.nd i) (p.nd_mem i) hp
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hs.1
  have hc := treeRecord_creation p.fixed j
  refine ⟨j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change j.val + 1 = (p.nd i).parent
    rw [hs.2.1, ← hj]; exact hc.symm
  · rw [hs.2.2, ← hj]; rfl
  · have := (Local.parentRecord_affine_fields p.fixed (p.nd_mem i) hp).1
    rw [this, ← hj]; rfl
  · have := (Local.parentRecord_affine_fields p.fixed (p.nd_mem i) hp).2.1
    rw [← hj] at this; exact this
  · have := (Local.parentRecord_affine_fields p.fixed (p.nd_mem i) hp).2.2
    rw [← hj] at this; exact this
  · have := (parentRecord_causal_fields p.fixed (p.nd_mem i) hp).2.1
    rw [this, ← hj]; rfl

theorem root_child (i : Fin p.n) (hp : p.par i = 0) :
    (p.nd i).parentGamma = rootGamma p.fixed ∧ (p.nd i).order = p.s - 1 :=
  ⟨root_parent_gamma p.fixed (p.nd_mem i) hp, Local.actual_root_child_order p.fixed (p.nd_mem i) hp⟩

/-- Records have order between `2` and `s - 1`. -/
theorem recd_order (i : Fin p.P) : 2 ≤ (p.recd i).node.order ∧ (p.recd i).node.order < p.s :=
  parameterTree_processed_orders p.fixed p.hs _ (p.recd_mem i)

/-- The leaf with index `e`. -/
def leafNode (e : Fin p.K) : Fin p.n := ⟨p.P + e.val, by rw [p.n_eq]; omega⟩

theorem leaf_order (e : Fin p.K) : (p.nd (p.leafNode e)).order = 1 := by
  have hmem : (parameterTree p.fixed).pending.get e ∈ (parameterTree p.fixed).pending :=
    List.get_mem _ _
  have h1 := parameterTree_leaf_order p.fixed p.hs _ hmem
  have hc := parameterTree_leaf_creation_at p.fixed e
  have hcr : (parameterTree p.fixed).pending.get e ∈ (parameterTree p.fixed).created := by
    rw [← parameterTree_queue_partition p.fixed]; exact List.mem_append.2 (Or.inr hmem)
  have heq := created_node_eq_of_creation_eq p.fixed hcr (p.nd_mem (p.leafNode e))
    (by rw [hc, p.nd_creation]; simp only [leafNode, P]; omega)
  rw [← heq, h1]

/-- Every nonroot node of index `≥ P` is a leaf. -/
theorem leaf_of_ge (i : Fin p.n) (hi : p.P ≤ i.val) :
    ∃ e : Fin p.K, p.leafNode e = i :=
  ⟨⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩, by
    apply Fin.ext; simp only [leafNode]; omega⟩

/-- No node has a leaf as parent. -/
theorem par_not_leaf (i : Fin p.n) : p.par i ≤ p.P := p.par_le_P i

end CUpUPar

end GelfondSarnak.PisotNumeration
