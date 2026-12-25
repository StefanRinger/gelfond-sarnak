import GelfondSarnak.Morphic.Components
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Nat.PrimeFin

/-!
# Tile lengths and the Cayley–Hamilton recurrence (`d:rational-primes`, arithmetic part)

Paper, Appendix E, proof of Lemma `d:tile-centres`/`d:rational-primes`: "Let `V` count the
letters from the first start to the second, and put `d_m = V L_m > 0`. … If `ξ` has finite
order, that order divides every sufficiently late `d_m`. Write `det(XI − M) = X^e f(X)` with
`f(0) ≠ 0`. Cayley–Hamilton gives a recurrence from `d_e` on whose constant coefficient is
`f(0)`. Running it backwards modulo a prime not dividing `f(0)` shows that every prime
dividing such an order divides `f(0) d_e`, a fixed nonzero integer."

This file proves the arithmetic: `L_m = M^m u` for the incidence matrix `M` and output
lengths `u` (`tileLen_eq_pow_mulVec`), the recurrence of `d_m = V L_m` from Cayley–Hamilton
(`copyDist_recurrence`), the backward induction modulo `p` (`prime_dvd_of_recurrence`) and
the resulting fixed nonzero integer (`exists_copyDistance_prime_bound`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Polynomial

/-- Backward induction modulo a prime in a linear recurrence whose coefficients vanish below
`e` and whose coefficient at `e` is prime to `p`: if `p` divides all late terms, it divides
`d_e`. -/
theorem prime_dvd_of_recurrence (d c : ℕ → ℤ) (n e : ℕ) (hen : e ≤ n)
    (hrec : ∀ m, ∑ i ∈ Finset.range (n + 1), c i * d (m + i) = 0)
    (hlow : ∀ i < e, c i = 0) {p : ℕ} (hp : p.Prime) (hpc : ¬ (p : ℤ) ∣ c e)
    (m0 : ℕ) (hd : ∀ m ≥ m0, (p : ℤ) ∣ d m) : (p : ℤ) ∣ d e := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have step : ∀ t, e ≤ t → (∀ m, t + 1 ≤ m → (p : ℤ) ∣ d m) → (p : ℤ) ∣ d t := by
    intro t het hlate
    have he : e ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsum := hrec (t - e)
    rw [← Finset.add_sum_erase _ _ he] at hsum
    have hrest : (p : ℤ) ∣ ∑ i ∈ (Finset.range (n + 1)).erase e, c i * d (t - e + i) := by
      refine Finset.dvd_sum fun i hi => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
      · rw [hlow i hlt, zero_mul]; exact dvd_zero _
      · exact dvd_mul_of_dvd_right (hlate _ (by omega)) _
    have hce : (p : ℤ) ∣ c e * d (t - e + e) := by
      have : c e * d (t - e + e) = -∑ i ∈ (Finset.range (n + 1)).erase e, c i * d (t - e + i) := by
        linarith
      rw [this]; exact (dvd_neg).mpr hrest
    rw [Nat.sub_add_cancel het] at hce
    rcases hpz.dvd_or_dvd hce with h | h
    · exact absurd h hpc
    · exact h
  have key : ∀ j m, e ≤ m → m0 ≤ m + j → (p : ℤ) ∣ d m := by
    intro j
    induction j with
    | zero => intro m _ hm; exact hd m (by omega)
    | succ j ih =>
      intro m hem hm
      exact step m hem fun m' hm' => ih m' (by omega) (by omega)
  exact key m0 e le_rfl (by omega)

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The incidence matrix `M_{bc} = #{occurrences of c in σ(b)}`. -/
def incidence : Matrix D.Letter D.Letter ℤ := fun b c => ((D.subst b).count c : ℤ)

/-- The tile lengths `L_m(b) = |U_m(b)|` as an integer vector. -/
def tileLen (m : ℕ) : D.Letter → ℤ := fun b => ((D.tile m b).length : ℤ)

theorem sum_map_eq_sum_count (l : List D.Letter) (h : D.Letter → ℤ) :
    (l.map h).sum = ∑ c, (l.count c : ℤ) * h c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

theorem tile_succ (m : ℕ) (b : D.Letter) : D.tile (m + 1) b = (D.subst b).flatMap (D.tile m) := by
  rw [tile_add]
  congr 1
  simp [letterIter, substWord]

theorem tileLen_succ (m : ℕ) : D.tileLen (m + 1) = D.incidence.mulVec (D.tileLen m) := by
  funext b
  simp only [tileLen, Matrix.mulVec, dotProduct, incidence]
  rw [tile_succ, List.length_flatMap, Nat.cast_list_sum, List.map_map]
  exact D.sum_map_eq_sum_count (D.subst b) _

/-- `L_m = M^m u`. -/
theorem tileLen_eq_pow_mulVec (m : ℕ) : D.tileLen m = (D.incidence ^ m).mulVec (D.tileLen 0) := by
  induction m with
  | zero => simp
  | succ m ih => rw [tileLen_succ, ih, Matrix.mulVec_mulVec, pow_succ']

/-- `d_m = V L_m`, the distance of two copies of an `m`-tile. -/
def copyDistance (V : D.Letter → ℕ) (m : ℕ) : ℕ := ∑ b, V b * (D.tile m b).length

theorem copyDistance_cast (V : D.Letter → ℕ) (m : ℕ) :
    (D.copyDistance V m : ℤ) = ∑ b, (V b : ℤ) * D.tileLen m b := by
  simp [copyDistance, tileLen]

/-- The functional `A ↦ V · (A u)`. -/
def copyFunctional (V : D.Letter → ℕ) : Matrix D.Letter D.Letter ℤ →ₗ[ℤ] ℤ where
  toFun A := ∑ b, (V b : ℤ) * (A.mulVec (D.tileLen 0)) b
  map_add' A B := by
    simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

theorem copyDistance_eq_functional (V : D.Letter → ℕ) (m : ℕ) :
    (D.copyDistance V m : ℤ) = D.copyFunctional V (D.incidence ^ m) := by
  rw [copyDistance_cast, tileLen_eq_pow_mulVec]
  rfl

/-- The Cayley–Hamilton recurrence of `d_m = V M^m u`. -/
theorem copyDist_recurrence (V : D.Letter → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (D.incidence.charpoly.natDegree + 1),
      D.incidence.charpoly.coeff i * (D.copyDistance V (m + i) : ℤ) = 0 := by
  have hCH := Matrix.aeval_self_charpoly D.incidence
  rw [aeval_eq_sum_range] at hCH
  have h2 : D.copyFunctional V (D.incidence ^ m *
      ∑ i ∈ Finset.range (D.incidence.charpoly.natDegree + 1),
        D.incidence.charpoly.coeff i • D.incidence ^ i) = 0 := by
    rw [hCH, mul_zero, map_zero]
  rw [Finset.mul_sum, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [copyDistance_eq_functional, mul_smul_comm, map_smul, smul_eq_mul, pow_add]

theorem tile_ne_nil (hD : D.Nonerasing) (m : ℕ) (b : D.Letter) : D.tile m b ≠ [] := by
  have h1 : D.letterIter m b ≠ [] := D.iterate_substWord_ne_nil hD.1 m (List.cons_ne_nil b [])
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil h1
  rw [tile, hcl, List.flatMap_cons]
  exact List.append_ne_nil_of_left_ne_nil (hD.2 c) _

theorem copyDistance_pos (hD : D.Nonerasing) {V : D.Letter → ℕ} (hV : V ≠ 0) (m : ℕ) :
    0 < D.copyDistance V m := by
  obtain ⟨b, hb⟩ : ∃ b, V b ≠ 0 := by
    by_contra h; push Not at h; exact hV (funext h)
  have hlen : 0 < (D.tile m b).length := List.length_pos_iff.mpr (D.tile_ne_nil hD m b)
  have : V b * (D.tile m b).length ≤ D.copyDistance V m :=
    Finset.single_le_sum (f := fun b => V b * (D.tile m b).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hb) hlen) this

/-- Paper, proof of d:rational-primes, last two sentences: there is a fixed nonzero integer
`K = f(0) d_e` such that every prime dividing all sufficiently late `d_m` divides `K`. -/
theorem exists_copyDistance_prime_bound (hD : D.Nonerasing) {V : D.Letter → ℕ} (hV : V ≠ 0) :
    ∃ K : ℕ, K ≠ 0 ∧ ∀ p : ℕ, p.Prime → (∃ m0, ∀ m ≥ m0, p ∣ D.copyDistance V m) → p ∣ K := by
  set χ := D.incidence.charpoly with hχ
  have hχ0 : χ ≠ 0 := (Matrix.charpoly_monic D.incidence).ne_zero
  set e := χ.natTrailingDegree
  have hce : χ.coeff e ≠ 0 := by
    have : χ.trailingCoeff ≠ 0 := mt trailingCoeff_eq_zero.mp hχ0
    exact this
  refine ⟨(χ.coeff e * (D.copyDistance V e : ℤ)).natAbs, ?_, fun p hp ⟨m0, hm0⟩ => ?_⟩
  · rw [Int.natAbs_ne_zero]
    exact mul_ne_zero hce (by exact_mod_cast (D.copyDistance_pos hD hV e).ne')
  · rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
    by_cases hpc : (p : ℤ) ∣ χ.coeff e
    · exact dvd_mul_of_dvd_left hpc _
    · refine dvd_mul_of_dvd_right ?_ _
      exact prime_dvd_of_recurrence (fun m => (D.copyDistance V m : ℤ)) χ.coeff χ.natDegree e
        (natTrailingDegree_le_natDegree χ) (D.copyDist_recurrence V)
        (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi) hp hpc m0
        (fun m hm => by exact_mod_cast hm0 m hm)

end MorphicPresentation

end

end GelfondSarnak.Morphic
