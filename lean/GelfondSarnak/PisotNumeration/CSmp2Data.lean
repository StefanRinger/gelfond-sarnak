import GelfondSarnak.PisotNumeration.CSmp2Near
import GelfondSarnak.PisotNumeration.CSmp2ResLaw

/-!
# The data measure on `(y, u)`

Paper, proof of Proposition `c:arithmetic-sampling`: "The resulting positive measure on
`(y, u)`, of mass `𝒲(y,u)/(YU)`, has total mass at most two. For the local theorem omit
`u = 0` …" (here `u ∈ [1, U]` from the start).

* `csmp2Data sh pp Jg U Y w`: the finite data measure with atoms `(y, u) ∈ J_g × [1, U]`,
  masses `w(y,u)/(YU)` and data `csmp2Datum pp y u`;
* `csmp2Data_sum`: `∑_ι mass_ι G(ι) = Y^{−1} ∑_{y ∈ J_g} 𝔼_{u∈[U]} w(y,u) G(y,u)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The atoms `(y, u) ∈ J_g × [1, U]`. -/
def csmp2Atoms (Jg : Finset ℤ) (U : ℕ) : Finset (ℤ × ℕ) := Jg ×ˢ Finset.Icc 1 U

theorem csmp2Atoms_u {Jg : Finset ℤ} {U : ℕ} (p : csmp2Atoms Jg U) : 1 ≤ p.1.2 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp p.2).2).1

/-- The atom of an index. -/
def csmp2Atom (Jg : Finset ℤ) (U : ℕ) (ι : Fin (csmp2Atoms Jg U).card) : csmp2Atoms Jg U :=
  (csmp2Atoms Jg U).equivFin.symm ι

/-- Paper: c:arithmetic-sampling. The data measure on `(y, u)`. -/
def csmp2Data {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jg : Finset ℤ) (U : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) : CSampLocalData sh where
  count := (csmp2Atoms Jg U).card
  mass ι := w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U)
  mass_nonneg ι := div_nonneg (hw _ _) (by positivity)
  datum ι := csmp2Datum pp (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2
    (csmp2Atoms_u (csmp2Atom Jg U ι))

/-- Sums over the data indices are sums over the atoms. -/
theorem csmp2_sum_atoms {M : Type*} [AddCommMonoid M] (Jg : Finset ℤ) (U : ℕ)
    (F : ℤ × ℕ → M) :
    ∑ ι : Fin (csmp2Atoms Jg U).card, F (csmp2Atom Jg U ι).1 =
      ∑ y ∈ Jg, ∑ u ∈ Finset.Icc 1 U, F (y, u) := by
  rw [show (∑ ι : Fin (csmp2Atoms Jg U).card, F (csmp2Atom Jg U ι).1) =
      ∑ p : csmp2Atoms Jg U, F p.1 from
    Equiv.sum_comp (csmp2Atoms Jg U).equivFin.symm (fun p => F p.1)]
  rw [Finset.sum_coe_sort (csmp2Atoms Jg U) F, csmp2Atoms, Finset.sum_product]

/-- `∑_ι mass_ι G(ι) = Y^{−1} ∑_{y ∈ J_g} 𝔼_{u∈[U]} w(y,u) G(y,u)`. -/
theorem csmp2Data_sum {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jg : Finset ℤ) (U : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) (G : ℤ × ℕ → ℝ) :
    ∑ ι, (csmp2Data pp Jg U Y hY w hw).mass ι * G (csmp2Atom Jg U ι).1 =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => w y u * G (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => w p.1 p.2 / (Y * U) * G p)
  simp only at h
  change ∑ ι, w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) *
    G (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupRealMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_inv]
  ring

end GelfondSarnak.PisotNumeration
