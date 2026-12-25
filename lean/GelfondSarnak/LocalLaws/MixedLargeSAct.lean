import GelfondSarnak.LocalLaws.MixedLargeSGt
import GelfondSarnak.PisotNumeration.COstSAct

/-!
# The actual summand of case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z: the summand
`f(n) = e(D(n) + ∑_{j ∈ S_z} θ_j z(P(n+j)) + ∑_a ∑_{j ∈ S_a} α_{aj} s_{q_a}(P(n+j)))` is the
`COst` summand of the Zeckendorf frequencies at all positions times the ordinary digit
characters, and the ordinary digit characters are the factor `Ω` of the grid summand whenever
all values lie in `[0, Q_a^{M_a})` ("the exact readout").

* `mixeds_phase_split`: `mixedPhase = costsF(θ') · e(ordinary part)`;
* `mixeds_omega_eq`: the ordinary factor `Ω(n)` is the product of the ordinary digit characters
  of all copies.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The ordinary part `∑_a ∑_{p ∈ Π} α'_{a,p} s_{q_a}(P(n+p))` of the phase. -/
def mixedsOrdPart (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (α : Fin r → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a, ∑ p ∈ mixedPositions Sz S, mixedsAlO S α a p * (ordZ (q a) (intEval P (n + p)) : ℝ)

/-- Paper: `cllt:jointtree`, "with factor `1` at absent positions": the summand is the `COst`
summand of the Zeckendorf frequencies `θ'` at all positions times the ordinary digit
characters. -/
theorem mixeds_phase_split (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (n : ℕ) :
    mixedPhase P q Sz S θ α D n =
      costsF mixedZeckA P (mixedPositions Sz S) (fun _ => 0) (mixedsThZ Sz θ) D n *
        GelfondSarnak.e (mixedsOrdPart P q Sz S α n) := by
  unfold mixedPhase costsF mixedsOrdPart
  rw [eR_eq_e, eR_eq_e, ← GelfondSarnak.e_add]
  congr 1
  have hz : ∑ j ∈ Sz, θ j * (zeckZ (intEval P (n + j)) : ℝ) =
      ∑ j ∈ mixedPositions Sz S, mixedsThZ Sz θ j *
        (costsScore mixedZeckA (intEval P (n + j) + 0) : ℝ) := by
    simp only [add_zero, mixedZeckA_score, mixedsThZ, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, mixedPositions, Finset.mem_union]
    tauto
  have ho : ∀ a, ∑ j ∈ S a, α a j * (ordZ (q a) (intEval P (n + j)) : ℝ) =
      ∑ p ∈ mixedPositions Sz S, mixedsAlO S α a p * (ordZ (q a) (intEval P (n + p)) : ℝ) := by
    intro a
    simp only [mixedsAlO, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, mixedPositions, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨Or.inr ⟨a, h⟩, h⟩
    · intro h; exact h.2
  rw [hz, Finset.sum_congr rfl fun a _ => ho a]
  ring_nf

/-- Paper: `cllt:mixed-translation`, "the exact readout": if the values `V_ij` of all copies
at `n` lie in `[0, Q_a^{M_a})`, the ordinary factor `Ω(n)` of the grid summand is the product of
the ordinary digit characters `e(± ∑_j ∑_a α'_{a,j} s_{q_a}(V_ij))`. -/
theorem mixeds_omega_eq {sh : COstLShape} (pp : COstSPoly sh) {r : ℕ} (q : Fin r → ℕ)
    (S : Fin r → Finset ℕ) (α : Fin r → ℕ → ℝ) (ε N : ℝ) (hq : ∀ a, 2 ≤ q a)
    (hW : ∀ a, 1 ≤ mixedsOW (q a) ε N)
    (hHM : ∀ a, mixedsOH (q a) ε N ≤ mixedsOM (q a) sh.Lstar ε N)
    (n : ℤ) (V : Fin sh.ng → Fin sh.nS → ℤ) (hV : ∀ i j, costsVR pp i j n = V i j)
    (h0 : ∀ i j, 0 ≤ V i j)
    (hlt : ∀ i j a, V i j < ((mixedsOQ (q a) ε N : ℕ) : ℤ) ^ mixedsOM (q a) sh.Lstar ε N) :
    mixedsOmega pp q S α ε N n = ∏ i, GelfondSarnak.e (ccharSign i *
      ∑ j, ∑ a, mixedsAlO S α a (pp.jj j) * (ordZ (q a) (V i j) : ℝ)) := by
  have hQ0 : ∀ a, 0 < mixedsOQ (q a) ε N := fun a => by
    unfold mixedsOQ; have := hq a; positivity
  -- the lower part
  have hA : ∏ i, ∏ j, mixedsOLower pp q S α ε N i j (costsVR pp i j n) =
      GelfondSarnak.e (∑ i, ∑ j, ccharSign i * ∑ a, mixedsAlO S α a (pp.jj j) *
        (digitSum (q a) (integerRemainder (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N)
          (V i j)) : ℝ)) := by
    rw [GelfondSarnak.e_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [GelfondSarnak.e_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold mixedsOLower mixedsOLow
    rw [hV, Int.floor_intCast]
  -- the upper part
  have hB : ∏ b : mixedsOrdL sh.ng r q sh.Lstar ε N, ∏ j,
      mixedsOUpF pp q S α ε N b j (fun m => costsVR pp b.1 j n * mixedsOV' q ε N b m) =
      GelfondSarnak.e (∑ i, ∑ a, ∑ k ∈ range (mixedsOM (q a) sh.Lstar ε N - mixedsOH (q a) ε N),
        ∑ j, ccharSign i * mixedsAlO S α a (pp.jj j) *
          (digitSum (q a) (integerBlock (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N + k)
            (V i j)) : ℝ)) := by
    rw [GelfondSarnak.e_sum, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [GelfondSarnak.e_sum, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [GelfondSarnak.e_sum, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [GelfondSarnak.e_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold mixedsOUpF mixedsOV'
    have hu : mixedsOU (⟨i, ⟨a, k⟩⟩ : mixedsOrdL sh.ng r q sh.Lstar ε N) =
        (mixedsOH (q a) ε N + k) + 1 := by unfold mixedsOU; simp only; omega
    simp only [hV]
    rw [hu, mixedsORead_eq (q a) _ (hQ0 a) (V i j)]
  have hsplit : ∀ i j a, (ordZ (q a) (V i j) : ℝ) =
      (digitSum (q a) (integerRemainder (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N) (V i j)) : ℝ) +
      ∑ k ∈ range (mixedsOM (q a) sh.Lstar ε N - mixedsOH (q a) ε N),
        (digitSum (q a) (integerBlock (mixedsOQ (q a) ε N) (mixedsOH (q a) ε N + k)
          (V i j)) : ℝ) :=
    fun i j a => mixeds_ordZ_split (hq a) (hW a) (hHM a) (V i j) (h0 i j) (hlt i j a)
  unfold mixedsOmega
  rw [hA, hB, ← GelfondSarnak.e_add, ← GelfondSarnak.e_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hsplit, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end GelfondSarnak.LocalLaws
