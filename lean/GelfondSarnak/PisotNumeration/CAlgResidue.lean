import GelfondSarnak.Pisot.Represent
import GelfondSarnak.PisotNumeration.Interface
import Mathlib.Data.ZMod.Basic

/-!
# Evaluation at `β = 1` and the digit-sum residue modulo `D = |f(1)|`

Paper, proof of `c:carry-ideal`: "Evaluation `β ↦ 1` maps `ℤ[1/β]` onto `ℤ/Dℤ`. Every finite
expansion evaluates to its digit sum."  Proof of `c:preperiod-residue`: "Evaluation at `β = 1`
is well defined modulo `f(1)`."  Proof of `c:pisot-resonance`: "Evaluation at `β = 1` counts its
digits modulo `D`."

* `calgEv β : ZInv β →+* ZMod (resonanceD β)`: the ring homomorphism on `ℤ[1/β] = Pisot.ZInv β`
  (the ring of Barge's weak finiteness `Pisot.WeakFiniteness`) characterised by
  `calgEv (x) = p(1)` whenever `β^m x = p(β)` with `p ∈ ℤ[X]` (`calgEv_eq_of_rep`); it sends
  `β` and `β^{−1}` to `1` and is surjective;
* finite expansions evaluate to their digit sums: `calgEv_hornerR` (a digit string read high
  first), `calgEv_finExp_repr` (`x = val(l)/β^e`, i.e. the digit sum `s_β(x)` of
  `c:finite-changes`), `calgEv_zpow_sum` (`∑_{i ∈ S} e_i β^i` with `S ⊂ ℤ` finite);
* the positive digit sum: `(z₊(x) mod D) = ev(Y_0(x))` for the integral part
  `Y_0(x) = ∑_{0 ≤ i} e_i(x) β^i ∈ ℤ[β]` of the greedy expansion, `x = Y_0(x) + r_0(x)`,
  `0 ≤ r_0(x) < 1` (`calg_posDigitSum_residue`, `calg_pisotScore_residue`); for integer
  inputs, `z₊(v) ≡ v − ev(r_0(v)) (mod D)` (`calg_posDigitSum_int_residue`).
* `calg_resonanceD_pos`: `D ≥ 1` for every Pisot number.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial

variable {β : ℝ}

/-- Every element of `ℤ[1/β]` is `p(β)/β^m` for an integer polynomial `p`. -/
theorem calg_zinv_rep {x : ℝ} (hx : x ∈ ZInv β) :
    ∃ (p : ℤ[X]) (m : ℕ), β ^ m * x = aeval β p := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    by_cases h0 : β = 0
    · exact ⟨0, 1, by simp [h0]⟩
    · exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ h0, map_one]⟩
  | algebraMap n => exact ⟨C n, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, m, hp⟩ := hx
    obtain ⟨q, n, hq⟩ := hy
    refine ⟨X ^ n * p + X ^ m * q, m + n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, ← hp, ← hq, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, m, hp⟩ := hx
    obtain ⟨q, n, hq⟩ := hy
    refine ⟨p * q, m + n, ?_⟩
    rw [map_mul, ← hp, ← hq, pow_add]
    ring

theorem calg_intCast_minpoly_eval_one [Fact (IsIntegral ℤ β)] :
    (((minpoly ℤ β).eval 1 : ℤ) : ZMod (resonanceD β)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold resonanceD
  exact Int.natAbs_dvd.2 dvd_rfl

/-- Evaluation at `1` is well defined modulo `D = |f(1)|` on representations `β^m x = p(β)`. -/
theorem calg_ev_wd [hβ : Fact (IsIntegral ℤ β)] {x : ℝ} {p q : ℤ[X]} {m n : ℕ}
    (hp : β ^ m * x = aeval β p) (hq : β ^ n * x = aeval β q) :
    ((p.eval 1 : ℤ) : ZMod (resonanceD β)) = ((q.eval 1 : ℤ) : ZMod (resonanceD β)) := by
  set r : ℤ[X] := X ^ n * p - X ^ m * q
  have hr : aeval β r = 0 := by
    simp only [r, map_sub, map_mul, map_pow, aeval_X, ← hp, ← hq]
    ring
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hβ.out hr
  have h1 : ((r.eval 1 : ℤ) : ZMod (resonanceD β)) = 0 := by
    rw [hg, eval_mul, Int.cast_mul, calg_intCast_minpoly_eval_one, zero_mul]
  simp only [r, eval_sub, eval_mul, eval_pow, eval_X, one_pow, one_mul, Int.cast_sub] at h1
  exact sub_eq_zero.1 h1

/-- The evaluation of an element of `ℤ[1/β]` at `β = 1`, as a function. -/
def calgEvFun [Fact (IsIntegral ℤ β)] (x : ZInv β) : ZMod (resonanceD β) :=
  (((calg_zinv_rep x.2).choose.eval 1 : ℤ) : ZMod (resonanceD β))

theorem calgEvFun_spec [Fact (IsIntegral ℤ β)] (x : ZInv β) {p : ℤ[X]} {m : ℕ}
    (h : β ^ m * (x : ℝ) = aeval β p) :
    calgEvFun x = ((p.eval 1 : ℤ) : ZMod (resonanceD β)) :=
  calg_ev_wd (calg_zinv_rep x.2).choose_spec.choose_spec h

variable (β) in
/-- Paper: c:carry-ideal (proof) and c:preperiod-residue. The evaluation `β ↦ 1`, a ring
homomorphism `ℤ[1/β] → ℤ/Dℤ`, `D = |f(1)|`. -/
def calgEv [Fact (IsIntegral ℤ β)] : ZInv β →+* ZMod (resonanceD β) where
  toFun := calgEvFun
  map_one' := by
    rw [calgEvFun_spec 1 (p := 1) (m := 0) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨p, m, hp⟩ := calg_zinv_rep x.2
    obtain ⟨q, n, hq⟩ := calg_zinv_rep y.2
    rw [calgEvFun_spec x hp, calgEvFun_spec y hq,
      calgEvFun_spec (x * y) (p := p * q) (m := m + n) (by
        rw [Subalgebra.coe_mul, map_mul, ← hp, ← hq, pow_add]; ring),
      eval_mul, Int.cast_mul]
  map_zero' := by
    rw [calgEvFun_spec 0 (p := 0) (m := 0) (by simp)]
    simp
  map_add' x y := by
    obtain ⟨p, m, hp⟩ := calg_zinv_rep x.2
    obtain ⟨q, n, hq⟩ := calg_zinv_rep y.2
    rw [calgEvFun_spec x hp, calgEvFun_spec y hq,
      calgEvFun_spec (x + y) (p := X ^ n * p + X ^ m * q) (m := m + n) (by
        rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, ← hp, ← hq,
          pow_add]; ring)]
    simp

section Eval

variable [Fact (IsIntegral ℤ β)]

/-- The defining property of `calgEv`: `ev(x) = p(1)` whenever `β^m x = p(β)`. -/
theorem calgEv_eq_of_rep {x : ℝ} (hx : x ∈ ZInv β) {p : ℤ[X]} {m : ℕ}
    (h : β ^ m * x = aeval β p) :
    calgEv β ⟨x, hx⟩ = ((p.eval 1 : ℤ) : ZMod (resonanceD β)) :=
  calgEvFun_spec ⟨x, hx⟩ h

theorem calg_aeval_mem_zinv (hβ0 : β ≠ 0) (p : ℤ[X]) : aeval β p ∈ ZInv β := by
  have h : aeval β p ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2
    (mem_zinv_self (Fact.out : IsIntegral ℤ β) hβ0)) h

theorem calgEv_aeval (hβ0 : β ≠ 0) (p : ℤ[X]) :
    calgEv β ⟨aeval β p, calg_aeval_mem_zinv hβ0 p⟩ = ((p.eval 1 : ℤ) : ZMod (resonanceD β)) :=
  calgEv_eq_of_rep _ (m := 0) (by simp)

/-- `ev(β) = 1`. -/
theorem calgEv_self (hβ0 : β ≠ 0) :
    calgEv β ⟨β, mem_zinv_self (Fact.out : IsIntegral ℤ β) hβ0⟩ = 1 := by
  rw [calgEv_eq_of_rep _ (p := X) (m := 0) (by simp)]
  simp

/-- `ev(β^{−1}) = 1`. -/
theorem calgEv_inv_self (hβ0 : β ≠ 0) : calgEv β ⟨β⁻¹, inv_mem_zinv β⟩ = 1 := by
  rw [calgEv_eq_of_rep _ (p := 1) (m := 1) (by rw [pow_one, mul_inv_cancel₀ hβ0, map_one])]
  simp

theorem calgEv_intCast (n : ℤ) :
    calgEv β ⟨(n : ℝ), Subalgebra.intCast_mem _ n⟩ = (n : ZMod (resonanceD β)) := by
  rw [calgEv_eq_of_rep _ (p := C n) (m := 0) (by simp)]
  simp

/-- Evaluation at `β = 1` is surjective onto `ℤ/Dℤ`. -/
theorem calgEv_surjective : Function.Surjective (calgEv β) := by
  intro a
  refine ⟨⟨((a.cast : ℤ) : ℝ), Subalgebra.intCast_mem _ _⟩, ?_⟩
  rw [calgEv_intCast, ZMod.intCast_cast, ZMod.cast_id', id]

/-! ### Finite expansions evaluate to their digit sums -/

/-- The integer polynomial of a digit string read high first. -/
def calgHornerP (l : List ℕ) : ℤ[X] := l.foldl (fun (a : ℤ[X]) (d : ℕ) => X * a + C (d : ℤ)) 0

omit [Fact (IsIntegral ℤ β)] in
theorem calg_aeval_hornerP (l : List ℕ) : aeval β (calgHornerP l) = hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => simp [calgHornerP]
  | append_singleton l d ih =>
    rw [hornerR_append, ← ih]
    simp [calgHornerP, List.foldl_append]

omit [Fact (IsIntegral ℤ β)] in
theorem calg_eval_one_hornerP (l : List ℕ) : (calgHornerP l).eval 1 = (l.sum : ℤ) := by
  induction l using List.reverseRecOn with
  | nil => simp [calgHornerP]
  | append_singleton l d ih =>
    have : (calgHornerP (l ++ [d])).eval 1 = (calgHornerP l).eval 1 + d := by
      simp [calgHornerP, List.foldl_append]
    rw [this, ih, List.sum_append]
    simp

/-- Paper: c:carry-ideal (proof). A digit string, read high first, evaluates to its digit
sum. -/
theorem calgEv_hornerR (hβ0 : β ≠ 0) (l : List ℕ) :
    calgEv β ⟨hornerR β l, hornerR_mem_zinv (Fact.out : IsIntegral ℤ β) hβ0 l⟩ =
      (l.sum : ZMod (resonanceD β)) := by
  rw [calgEv_eq_of_rep _ (p := calgHornerP l) (m := 0) (by rw [calg_aeval_hornerP]; simp),
    calg_eval_one_hornerP]
  exact Int.cast_natCast _

/-- Paper: c:carry-ideal (proof), "every finite expansion evaluates to its digit sum": if
`x = val(l)/β^e` (e.g. the finite greedy expansion of `x ∈ Fin(β)`, `Pisot.FinExp`), then
`ev(x) = ∑ l = s_β(x)` modulo `D`. -/
theorem calgEv_finExp_repr (hβ0 : β ≠ 0) {x : ℝ} (hx : x ∈ ZInv β) (l : List ℕ) (e : ℕ)
    (h : x = hornerR β l / β ^ e) : calgEv β ⟨x, hx⟩ = (l.sum : ZMod (resonanceD β)) := by
  rw [calgEv_eq_of_rep hx (p := calgHornerP l) (m := e) (by
      rw [calg_aeval_hornerP, h]; field_simp), calg_eval_one_hornerP]
  exact Int.cast_natCast _

theorem calg_zpow_sum_mem (hβ0 : β ≠ 0) (S : Finset ℤ) (e : ℤ → ℤ) :
    ∑ i ∈ S, (e i : ℝ) * β ^ i ∈ ZInv β := by
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact Subalgebra.pow_mem _ (mem_zinv_self (Fact.out : IsIntegral ℤ β) hβ0) _
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact Subalgebra.pow_mem _ (inv_mem_zinv β) _

/-- Paper: c:carry-ideal (proof). A finite expansion `∑_{i ∈ S} e_i β^i` with places in `ℤ`
and integer digits evaluates to `∑ e_i` modulo `D`. -/
theorem calgEv_zpow_sum (hβ0 : β ≠ 0) (S : Finset ℤ) (e : ℤ → ℤ) :
    calgEv β ⟨∑ i ∈ S, (e i : ℝ) * β ^ i, calg_zpow_sum_mem hβ0 S e⟩ =
      ((∑ i ∈ S, e i : ℤ) : ZMod (resonanceD β)) := by
  set M : ℕ := ∑ i ∈ S, (-i).toNat
  have hM : ∀ i ∈ S, 0 ≤ i + M := fun i hi => by
    have : (-i).toNat ≤ M := Finset.single_le_sum (f := fun i : ℤ => (-i).toNat)
      (fun _ _ => Nat.zero_le _) hi
    have h2 : -i ≤ ((-i).toNat : ℤ) := Int.self_le_toNat _
    omega
  rw [calgEv_eq_of_rep _ (p := ∑ i ∈ S, C (e i) * X ^ (i + M).toNat) (m := M)]
  · simp [eval_finsetSum]
  · rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq, eq_intCast]
    have h1 : β ^ (i + M).toNat = β ^ i * β ^ M := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hM i hi), zpow_add₀ hβ0, zpow_natCast]
    rw [h1]
    ring

/-! ### The positive digit sum modulo `D` -/

omit [Fact (IsIntegral ℤ β)] in
theorem calg_Yh_zero_eq_sum (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    Yh β x 0 = ∑ i ∈ Finset.range (topPlace β x), (digitAt β x i : ℝ) * β ^ i := by
  have h := sum_digits_eq_Yh hβ hx 0 (topPlace β x + 1) (by unfold topIdx; omega)
  rw [← h, Finset.sum_range_succ, digitAt_eq_zero hβ (by simp)]
  simp

theorem calg_Yh_zero_mem (hβ : 1 < β) (x : ℝ) : Yh β x 0 ∈ ZInv β :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2
    (mem_zinv_self (Fact.out : IsIntegral ℤ β) (by linarith))) (Yh_mem x 0)

/-- Paper: c:pisot-resonance (proof) and c:preperiod-residue, case (P). The positive digit
sum is the evaluation at `β = 1` of the integral part of the greedy expansion:
`z₊(x) ≡ ev(Y_0(x)) (mod D)` with `Y_0(x) = ∑_{0 ≤ i} e_i(x) β^i`, `x = Y_0(x) + r_0(x)`,
`0 ≤ r_0(x) < 1`. -/
theorem calg_posDigitSum_residue (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    ((posDigitSum β x : ℕ) : ZMod (resonanceD β)) = calgEv β ⟨Yh β x 0, calg_Yh_zero_mem hβ x⟩ ∧
      Yh β x 0 = ∑ i ∈ Finset.range (topPlace β x), (digitAt β x i : ℝ) * β ^ i ∧
      x = Yh β x 0 + rh β x 0 ∧ 0 ≤ rh β x 0 ∧ rh β x 0 < 1 := by
  have hsum := calg_Yh_zero_eq_sum hβ hx
  refine ⟨?_, hsum, ?_, (rh_mem hβ hx 0).1, (rh_mem hβ hx 0).2⟩
  · have hbe : β ≠ 0 := by linarith
    rw [calgEv_eq_of_rep _ (p := ∑ i ∈ Finset.range (topPlace β x),
        C ((digitAt β x i : ℕ) : ℤ) * X ^ i) (m := 0)]
    · simp [posDigitSum, eval_finsetSum]
    · rw [pow_zero, one_mul, hsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
  · have := eq_pow_mul_Yh_add hβ x 0
    simpa using this

/-- Paper: c:pisot-character, case (P), the score `z(v) = z₊(v/c)` modulo `D`:
`z(v) ≡ ev(Y_0(v/c)) (mod D)` for `v ≥ 0`, where `v/c = Y_0(v/c) + r_0(v/c)`. -/
theorem calg_pisotScore_residue (hβ : 1 < β) {c : ℝ} (hc : 0 < c) {v : ℤ} (hv : 0 ≤ v) :
    ((pisotScore β c v : ℕ) : ZMod (resonanceD β)) =
        calgEv β ⟨Yh β ((v : ℝ) / c) 0, calg_Yh_zero_mem hβ _⟩ ∧
      (v : ℝ) / c = Yh β ((v : ℝ) / c) 0 + rh β ((v : ℝ) / c) 0 ∧
      0 ≤ rh β ((v : ℝ) / c) 0 ∧ rh β ((v : ℝ) / c) 0 < 1 := by
  have hx : 0 ≤ (v : ℝ) / c := div_nonneg (by exact_mod_cast hv) hc.le
  obtain ⟨h1, -, h3, h4, h5⟩ := calg_posDigitSum_residue hβ hx
  refine ⟨?_, h3, h4, h5⟩
  simp only [pisotScore, hv, ite_true]
  exact h1

theorem calg_rh_zero_mem (hβ : 1 < β) {x : ℝ} (hx : x ∈ ZInv β) : rh β x 0 ∈ ZInv β := by
  have : rh β x 0 = x - Yh β x 0 := by
    have := eq_pow_mul_Yh_add hβ x 0
    simp only [pow_zero, one_mul] at this
    linarith
  rw [this]
  exact Subalgebra.sub_mem _ hx (calg_Yh_zero_mem hβ x)

/-- Paper: c:preperiod-residue, case (P) analogue with `c = 1`: for an integer `v ≥ 0`,
`z₊(v) ≡ v − ev(r_0(v)) (mod D)`, where `r_0(v) ∈ ℤ[β] ∩ [0, 1)` is the fractional remainder
of the greedy expansion. -/
theorem calg_posDigitSum_int_residue (hβ : 1 < β) {v : ℤ} (hv : 0 ≤ v) :
    ((posDigitSum β v : ℕ) : ZMod (resonanceD β)) =
      (v : ZMod (resonanceD β)) -
        calgEv β ⟨rh β v 0, calg_rh_zero_mem hβ (Subalgebra.intCast_mem _ v)⟩ := by
  have hx : (0 : ℝ) ≤ v := by exact_mod_cast hv
  obtain ⟨h1, -, h3, -, -⟩ := calg_posDigitSum_residue hβ hx
  rw [h1, eq_sub_iff_add_eq, ← calgEv_intCast, ← map_add]
  congr 1
  exact Subtype.ext (by simp only [Subalgebra.coe_add]; linarith)

end Eval

/-- `D = |f(1)| ≥ 1` for every Pisot number: `1` is not a conjugate of `β`. -/
theorem calg_resonanceD_pos (hP : IsPisot β) : 0 < resonanceD β := by
  unfold resonanceD
  refine Int.natAbs_pos.2 fun h => ?_
  have h1 : Polynomial.aeval (1 : ℂ) (minpoly ℤ β) = 0 := by
    have := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : ℤ) (minpoly ℤ β)
    rw [map_one] at this
    rw [this, h, map_zero]
  have hne : (1 : ℂ) ≠ (β : ℂ) := by
    intro h2
    have : (1 : ℝ) = β := by exact_mod_cast h2
    linarith [hP.2.1]
  have := hP.2.2 1 h1 hne
  simp at this

end GelfondSarnak.PisotNumeration
