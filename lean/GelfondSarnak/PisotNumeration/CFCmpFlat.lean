import GelfondSarnak.PisotNumeration.CFCmpDecomp

/-!
# Flat paths

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`: "There are fixed many
terms, all coefficients of modulus at most one." The nested path sum `cfcmpPathSum` over the
windows `g 0, …, g (n−1)` is the sum over flat paths `π : Fin n → T` of the products of the
ordinary entries along the path (`cfcmpChain`), times the terminal row at the last triple
(`cfcmp_pathSum_flat`). Each product has at most one nonzero factor pattern for a given input,
and every factor is `0` or `1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

open Classical in
/-- The product of the ordinary entries along the flat path `π` from `t` through the windows
`g`. -/
def cfcmpChain (Nm : Automaton (⌊β⌋₊ + 1) Q) (t : CMatTriple Q) {n : ℕ}
    (g : Fin n → List (Dig β)) (π : Fin n → CMatTriple Q) : ℂ :=
  ∏ i : Fin n, if cfcmpStep Nm ((Fin.cons t π : Fin (n + 1) → CMatTriple Q) i.castSucc) (g i) =
    π i then 1 else 0

/-- The last triple of a flat path from `t`. -/
def cfcmpLast (t : CMatTriple Q) {n : ℕ} (π : Fin n → CMatTriple Q) : CMatTriple Q :=
  (Fin.cons t π : Fin (n + 1) → CMatTriple Q) (Fin.last n)

omit [Fintype Q] in
/-- Every chain weight is `0` or `1`; in particular it is bounded by one. -/
theorem cfcmp_chain_norm_le (t : CMatTriple Q) {n : ℕ} (g : Fin n → List (Dig β))
    (π : Fin n → CMatTriple Q) : ‖cfcmpChain Nm t g π‖ ≤ 1 := by
  classical
  unfold cfcmpChain
  rw [Finset.prod_boole]
  split_ifs <;> simp

omit [Fintype Q] in
open Classical in
theorem cfcmp_chain_cons (t a : CMatTriple Q) {n : ℕ} (g : Fin (n + 1) → List (Dig β))
    (π : Fin n → CMatTriple Q) :
    cfcmpChain Nm t g (Fin.cons a π) =
      (if cfcmpStep Nm t (g 0) = a then (1 : ℂ) else 0) *
        cfcmpChain Nm a (fun i => g i.succ) π := by
  classical
  unfold cfcmpChain
  rw [Fin.prod_univ_succ]
  congr 1

omit [Fintype Q] [DecidableEq Q] in
theorem cfcmp_last_cons (t a : CMatTriple Q) {n : ℕ} (π : Fin n → CMatTriple Q) :
    cfcmpLast t (Fin.cons a π : Fin (n + 1) → CMatTriple Q) = cfcmpLast a π := by
  unfold cfcmpLast
  rw [← Fin.succ_last, Fin.cons_succ]

/-- The nested path sum is the sum over flat paths of the chain weights times the terminal row
at the last triple. -/
theorem cfcmp_pathSum_flat (hfin : (caps β).Finite) : ∀ (n : ℕ) (g : Fin n → List (Dig β))
    (Φ : CMatTriple Q → ℂ) (t : CMatTriple Q),
    cfcmpPathSum Nm hfin (List.ofFn g) Φ t =
      ∑ π : Fin n → (cfcmpTriples (Q := Q) hfin), cfcmpChain Nm t g (fun i => (π i : CMatTriple Q)) *
        Φ (cfcmpLast t fun i => (π i : CMatTriple Q))
  | 0, g, Φ, t => by
    rw [List.ofFn_zero]
    simp [cfcmpPathSum, cfcmpChain, cfcmpLast]
  | n + 1, g, Φ, t => by
    classical
    rw [List.ofFn_succ]
    simp only [cfcmpPathSum]
    rw [← Finset.sum_coe_sort (cfcmpTriples (Q := Q) hfin)]
    simp only [cfcmp_pathSum_flat hfin n (fun i => g i.succ) Φ, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => (cfcmpTriples (Q := Q) hfin)) _ _
      fun p => ?_
    have hcoe : (fun i => ((Fin.consEquiv (fun _ => (cfcmpTriples (Q := Q) hfin)) p) i :
        CMatTriple Q)) = Fin.cons (p.1 : CMatTriple Q) (fun i => (p.2 i : CMatTriple Q)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [hcoe, cfcmp_chain_cons, cfcmp_last_cons, mul_assoc]

end GelfondSarnak.PisotNumeration
