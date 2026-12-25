import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.Pisot.TraceChange
import GelfondSarnak.Pisot.Represent
import GelfondSarnak.PisotNumeration.CTorWindowAux

/-!
# The integer remainder through the lift at a cut

Paper, c:pisot-lower-elimination: "`R_L(v)/D_1 = Λ_l(λ) − ∑_{L ≤ i < l} Tr(cβ^i) e_i` with
`Λ_l(λ) = −∑_j λ_j Tr(cβ^{l+j})` for the lift `λ` at the cut `l`; it is integral, so it is
stable when the variation is `< 1`."

* `clowTr c D₁ l j = Tr(D₁ c β^{l+j})`;
* `clow_trace_dual_expand`: `∑_j Tr(b β^j) η_j = b` (trace-dual basis);
* `clow_lift_tr`: for the lift `λ = physPoint(−x/β^l) + n` at the cut `l` (with
  `phys λ = −r_l(x)`), `∑_j λ_j Tr(D₁cβ^{l+j}) = −D₁ c x + ∑_{i ≥ l} e_i(x) Tr(D₁cβ^i)`;
* `clow_remReal_eq`: Paper, c:pisot-lower-elimination;
* `clow_remReal_int`: the remainder is an integer;
* `clow_rem_stable`: equal digits on `[L, l)` and lifts whose pairing with the trace row differs
  by less than one give equal remainders.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The trace row `Tr(D₁ c β^{l+j})`. -/
def clowTr (c : Fld β) (D₁ l : ℕ) (j : Fin (dimP β)) : ℝ := trPow β (l + j) ((D₁ : Fld β) * c)

theorem clow_trace_dualB_repr (b : Fld β) (k : Fin (dimP β)) :
    Algebra.trace ℚ (Fld β) (b * gen β ^ (k : ℕ)) = (dualB β).repr b k := by
  conv_lhs => rw [← (dualB β).sum_repr b]
  rw [Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul, trace_dualB_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The trace-dual expansion `∑_j Tr(b β^j) η_j = b`. -/
theorem clow_trace_dual_expand (b : Fld β) :
    ∑ j : Fin (dimP β), ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) * eta β j =
      (b : ℝ) := by
  simp_rw [clow_trace_dualB_repr]
  conv_rhs => rw [← (dualB β).sum_repr b]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.smul_def, IntermediateField.coe_mul]
  unfold eta
  congr 1

theorem clow_trace_ofCoords (b : Fld β) (n : Fin (dimP β) → ℤ) :
    ∑ j : Fin (dimP β), (n j : ℝ) * ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ (Fld β) (b * ofCoords β n) : ℚ) : ℝ) := by
  unfold ofCoords
  rw [Finset.mul_sum, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show b * ((n j : Fld β) * gen β ^ (j : ℕ)) = (n j : ℚ) • (b * gen β ^ (j : ℕ)) by
    rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  push_cast; ring

/-- Paper, c:pisot-lower-elimination (the lift pairing): for the lift `λ = physPoint(−x/β^l) + n` at
the cut `l`, `∑_j λ_j Tr(D₁cβ^{l+j}) = −D₁ c x + ∑_{i ≥ l} e_i(x) Tr(D₁ c β^i)`. -/
theorem clow_lift_tr (hβ : 1 < β) (c : Fld β) (D₁ l : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (n : Fin (dimP β) → ℤ)
    (hlift : phys β (physPoint β (-(x / β ^ l)) + fun k => (n k : ℝ)) = -rh β x l) :
    ∑ j, (physPoint β (-(x / β ^ l)) + fun k => (n k : ℝ)) j * clowTr c D₁ l j =
      -((D₁ : ℝ) * (c : ℝ) * x) + ∑ i ∈ range (topIdx β x l + 1 - l),
        (digitAt β x (l + i) : ℝ) * trPow β (l + i) ((D₁ : Fld β) * c) := by
  have hβ0 : 0 < β := by linarith
  set a : Fld β := (D₁ : Fld β) * c with ha
  set b : Fld β := a * gen β ^ l with hb
  have hT : ∀ j : Fin (dimP β), clowTr c D₁ l j =
      ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) := by
    intro j
    unfold clowTr trPow
    rw [show gen β ^ (l + (j : ℕ)) * a = b * gen β ^ (j : ℕ) by rw [hb, pow_add]; ring]
  simp_rw [hT, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  -- the physical part
  have h1 : ∑ j, physPoint β (-(x / β ^ l)) j *
      ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) = -((D₁ : ℝ) * (c : ℝ) * x) := by
    unfold physPoint
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp_rw [mul_comm (eta β _)]
    rw [clow_trace_dual_expand, hb, ha]
    push_cast
    have hg : ((gen β : Fld β) : ℝ) = β := rfl
    rw [hg]
    field_simp
  -- the integer part
  have hY : ((ofCoords β n : Fld β) : ℝ) = Yh β x l := by
    rw [coe_ofCoords]
    have e := hlift
    rw [phys_add, phys_physPoint] at e
    unfold rh at e
    unfold phys at e
    linarith
  have hm : ofCoords β n = ∑ i ∈ range (topIdx β x l + 1 - l),
      ((digitAt β x (l + i) : ℕ) : Fld β) * gen β ^ i := by
    apply Subtype.val_injective
    show ((ofCoords β n : Fld β) : ℝ) = ((∑ i ∈ range (topIdx β x l + 1 - l),
      ((digitAt β x (l + i) : ℕ) : Fld β) * gen β ^ i : Fld β) : ℝ)
    rw [hY, Yh_eq_sum hβ hx]
    push_cast
    rfl
  have h2 : ∑ j, (n j : ℝ) * ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) =
      ∑ i ∈ range (topIdx β x l + 1 - l),
        (digitAt β x (l + i) : ℝ) * trPow β (l + i) a := by
    rw [clow_trace_ofCoords, hm, Finset.mul_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold trPow
    rw [show b * ((digitAt β x (l + i) : Fld β) * gen β ^ i) =
      ((digitAt β x (l + i) : ℕ) : ℚ) • (gen β ^ (l + i) * a) by
      rw [Rat.smul_def, hb, pow_add]; push_cast; ring, map_smul, smul_eq_mul]
    push_cast; ring
  have h2' : ∑ j, (fun k => (n k : ℝ)) j *
      ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) =
      ∑ j, (n j : ℝ) * ((Algebra.trace ℚ (Fld β) (b * gen β ^ (j : ℕ)) : ℚ) : ℝ) := rfl
  rw [h1, h2', h2]

/-- The digit sum of `clocRemReal` split at the cut `l`. -/
theorem clow_digit_sum_split (hβ : 1 < β) {x : ℝ} {L l : ℕ} (hLl : L ≤ l) (f : ℕ → ℝ) :
    ∑ i ∈ Ico L (topPlace β x), f i * (digitAt β x i : ℝ) =
      ∑ i ∈ Ico L l, f i * (digitAt β x i : ℝ) +
        ∑ i ∈ range (topIdx β x l + 1 - l), f (l + i) * (digitAt β x (l + i) : ℝ) := by
  have hz : ∀ i, topPlace β x ≤ i → f i * (digitAt β x i : ℝ) = 0 := fun i hi => by
    rw [digitAt_eq_zero hβ hi]; simp
  have htop : topPlace β x ≤ topIdx β x l + 1 := by unfold topIdx; omega
  have hl : l ≤ topIdx β x l + 1 := by unfold topIdx; omega
  have e1 : ∑ i ∈ Ico L (topPlace β x), f i * (digitAt β x i : ℝ) =
      ∑ i ∈ Ico L (topIdx β x l + 1), f i * (digitAt β x i : ℝ) := by
    by_cases hLt : L ≤ topPlace β x
    · rw [← Finset.sum_Ico_consecutive _ hLt htop]
      rw [Finset.sum_eq_zero (s := Ico (topPlace β x) (topIdx β x l + 1)) fun i hi =>
        hz i (Finset.mem_Ico.1 hi).1, add_zero]
    · push Not at hLt
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      refine (Finset.sum_eq_zero fun i hi => hz i ?_).symm
      have := (Finset.mem_Ico.1 hi).1; omega
  rw [e1, ← Finset.sum_Ico_consecutive _ hLl hl]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]

/-- Paper: c:pisot-lower-elimination. -/
theorem clow_remReal_eq (hβ : 1 < β) (c : Fld β) (hc : 0 < (c : ℝ)) (D₁ : ℕ) {L l : ℕ}
    (hLl : L ≤ l) {v : ℝ} (hv : 0 ≤ v) (n : Fin (dimP β) → ℤ)
    (hlift : phys β (physPoint β (-(v / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) =
      -rh β (v / (c : ℝ)) l) :
    clocRemReal β c D₁ L v =
      -∑ j, (physPoint β (-(v / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) j * clowTr c D₁ l j -
        ∑ i ∈ Ico L l, trPow β i ((D₁ : Fld β) * c) * (digitAt β (v / (c : ℝ)) i : ℝ) := by
  have hx : 0 ≤ v / (c : ℝ) := div_nonneg hv hc.le
  rw [clow_lift_tr hβ c D₁ l hx n hlift]
  unfold clocRemReal
  have htr : ∀ i, (D₁ : ℝ) * ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) =
      trPow β i ((D₁ : Fld β) * c) := by
    intro i
    unfold trPow
    rw [show gen β ^ i * ((D₁ : Fld β) * c) = ((D₁ : ℕ) : ℚ) • (c * gen β ^ i) by
      rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
    push_cast; ring
  rw [mul_sub, Finset.mul_sum]
  simp_rw [← mul_assoc, htr]
  rw [clow_digit_sum_split hβ hLl]
  have hcx : (D₁ : ℝ) * (c : ℝ) * (v / (c : ℝ)) = D₁ * v := by field_simp
  rw [hcx]
  simp_rw [mul_comm (trPow β _ _) (digitAt β _ _ : ℝ)]
  ring

/-- The remainder is an integer. -/
theorem clow_remReal_int (c : Fld β) (D₁ : ℕ) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c))
    (L : ℕ) (v : ℕ) : ∃ m : ℤ, clocRemReal β c D₁ L v = m := by
  have htr : ∀ i, (D₁ : ℝ) * ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) =
      trPow β i ((D₁ : Fld β) * c) := by
    intro i
    unfold trPow
    rw [show gen β ^ i * ((D₁ : Fld β) * c) = ((D₁ : ℕ) : ℚ) • (c * gen β ^ i) by
      rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
    push_cast; ring
  choose m hm using fun i => trPow_eq_int hD₁c i
  refine ⟨D₁ * v - ∑ i ∈ Ico L (topPlace β ((v : ℝ) / (c : ℝ))),
    m i * (digitAt β ((v : ℝ) / (c : ℝ)) i : ℤ), ?_⟩
  unfold clocRemReal
  rw [mul_sub, Finset.mul_sum]
  simp_rw [← mul_assoc, htr, hm]
  push_cast
  ring

/-- Paper, c:pisot-lower-elimination (stability): equal digits on `[L, l)` and lifts at the cut `l`
whose trace pairings differ by less than one give the same integer remainder. -/
theorem clow_rem_stable (hβ : 1 < β) (c : Fld β) (hc : 0 < (c : ℝ)) (D₁ : ℕ)
    (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) {L l : ℕ} (hLl : L ≤ l) (v v' : ℕ)
    (n n' : Fin (dimP β) → ℤ)
    (hlift : phys β (physPoint β (-((v : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) =
      -rh β ((v : ℝ) / (c : ℝ)) l)
    (hlift' : phys β (physPoint β (-((v' : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n' k : ℝ)) =
      -rh β ((v' : ℝ) / (c : ℝ)) l)
    (hdig : ∀ i ∈ Ico L l, digitAt β ((v : ℝ) / (c : ℝ)) i = digitAt β ((v' : ℝ) / (c : ℝ)) i)
    (hsmall : |∑ j, ((physPoint β (-((v : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) j -
        (physPoint β (-((v' : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n' k : ℝ)) j) *
          clowTr c D₁ l j| < 1) :
    clocRem β c D₁ L v = clocRem β c D₁ L v' := by
  obtain ⟨m, hm⟩ := clow_remReal_int c D₁ hD₁c L v
  obtain ⟨m', hm'⟩ := clow_remReal_int c D₁ hD₁c L v'
  have e := clow_remReal_eq hβ c hc D₁ hLl (Nat.cast_nonneg v) n hlift
  have e' := clow_remReal_eq hβ c hc D₁ hLl (Nat.cast_nonneg v') n' hlift'
  have hd : clocRemReal β c D₁ L v - clocRemReal β c D₁ L v' =
      -∑ j, ((physPoint β (-((v : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) j -
        (physPoint β (-((v' : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n' k : ℝ)) j) *
          clowTr c D₁ l j := by
    have hsum : ∑ i ∈ Ico L l, trPow β i ((D₁ : Fld β) * c) *
        (digitAt β ((v : ℝ) / (c : ℝ)) i : ℝ) = ∑ i ∈ Ico L l, trPow β i ((D₁ : Fld β) * c) *
        (digitAt β ((v' : ℝ) / (c : ℝ)) i : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [hdig i hi]
    rw [e, e', hsum]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hmm : m = m' := by
    have h1 : |((m - m' : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [← hm, ← hm', hd, abs_neg]
      exact hsmall
    have h2 : |m - m'| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  unfold clocRem
  rw [hm, hm', hmm]

theorem clow_Amul_iter_physPoint (j : ℕ) (s : ℝ) :
    Amul^[j] (physPoint β s) = physPoint β (β ^ j * s) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Amul_physPoint, ih, pow_succ]
    ring_nf

/-- The lift at the cut `h − j` of the canonical coding (`CTorCodeStatement` (a)) is
`physPoint(−x/β^{h−j})` plus an integral vector, with physical part `−r_{h−j}(x)`. -/
theorem clow_lift_rep (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {h n j : ℕ} (hjn : j ≤ n)
    (hjh : j ≤ h) (κ : CTorCoding β (ctorProj (physPoint β (-(x / β ^ h)))) n) :
    ∃ m : Fin (dimP β) → ℤ,
      κ.liftAt j = physPoint β (-(x / β ^ (h - j))) + fun k => (m k : ℝ) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨κ', hκ'l, -⟩ := CTorCoding.restrict' hP (j := j) (k := n - j) (by omega) κ
  have hp := κ'.proj_lift
  rw [hκ'l, ctorA_iterate_proj, clow_Amul_iter_physPoint] at hp
  have he : β ^ j * -(x / β ^ h) = -(x / β ^ (h - j)) := by
    have : β ^ h = β ^ (h - j) * β ^ j := by rw [← pow_add, Nat.sub_add_cancel hjh]
    rw [this]
    field_simp
  rw [he] at hp
  obtain ⟨m, hm⟩ := ctorProj_eq_iff.1 hp
  exact ⟨m, hm⟩

end GelfondSarnak.PisotNumeration
