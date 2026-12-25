import GelfondSarnak.Morphic.ShortProjectedArcs
import GelfondSarnak.Morphic.MinorAnalysis

/-!
# Major arcs of Lemma d:short-projected: transfer to rational frequencies

Paper, proof of Lemma d:short-projected, major arcs: "Use the zero-frequency bound at
`H' = ⌊H/W²⌋`. For `|α − a/q| ≤ W/H` the replacement of `a/q` by `α` costs `O(WH'/H)` in norm.
Split the length-`H` mean into length-`H'` blocks and a remainder. Invariance makes block norms
equal, and the remainder costs `O(H'/H)`."

* `norm_shortOp_le`: for an isometry `U`,
  `‖L_{H,α}v‖ ≤ ‖L_{H',β}v‖ + (2πH'|α − β| + H'/H)‖v‖`.

The bound at rational frequencies and the conclusion are in `MajorSqrt.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### Short sums of an isometry -/

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : E →ₗᵢ[ℂ] E)

/-- The unnormalized short sum `∑_{j<H} e((j+1)α) U^{j+1} v`. -/
def rawShort (H : ℕ) (α : ℝ) (v : E) : E :=
  ∑ j ∈ Finset.range H, ephase (((j + 1 : ℕ) : ℝ) * α) • (⇑U)^[j + 1] v

theorem norm_iterate_isometry (k : ℕ) (v : E) : ‖(⇑U)^[k] v‖ = ‖v‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', LinearIsometry.norm_map, ih]

theorem iterate_isometry_sum {ι : Type*} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (⇑U)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (⇑U)^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm

theorem iterate_isometry_smul (c : ℂ) (w : E) (k : ℕ) :
    (⇑U)^[k] (c • w) = c • (⇑U)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

theorem rawShort_add (m n : ℕ) (α : ℝ) (v : E) :
    rawShort U (m + n) α v = rawShort U m α v +
      ∑ i ∈ Finset.range n, ephase (((m + i + 1 : ℕ) : ℝ) * α) • (⇑U)^[m + i + 1] v := by
  rw [rawShort, rawShort, Finset.sum_range_add]

theorem rawShort_block (m H' : ℕ) (α : ℝ) (v : E) :
    ∑ i ∈ Finset.range H', ephase (((m + i + 1 : ℕ) : ℝ) * α) • (⇑U)^[m + i + 1] v =
      ephase ((m : ℝ) * α) • (⇑U)^[m] (rawShort U H' α v) := by
  rw [rawShort, iterate_isometry_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_isometry_smul, smul_smul, ← ephase_add, ← Function.iterate_add_apply]
  congr 2
  push_cast; ring

theorem norm_rawShort_mul_le (H' k : ℕ) (α : ℝ) (v : E) :
    ‖rawShort U (k * H') α v‖ ≤ k * ‖rawShort U H' α v‖ := by
  induction k with
  | zero => simp [rawShort]
  | succ k ih =>
    rw [Nat.succ_mul, rawShort_add, rawShort_block]
    calc ‖rawShort U (k * H') α v + ephase (((k * H' : ℕ) : ℝ) * α) •
          (⇑U)^[k * H'] (rawShort U H' α v)‖
        ≤ ‖rawShort U (k * H') α v‖ + ‖ephase (((k * H' : ℕ) : ℝ) * α) •
          (⇑U)^[k * H'] (rawShort U H' α v)‖ := norm_add_le _ _
      _ = ‖rawShort U (k * H') α v‖ + ‖rawShort U H' α v‖ := by
          rw [norm_smul, norm_ephase, one_mul, norm_iterate_isometry]
      _ ≤ k * ‖rawShort U H' α v‖ + ‖rawShort U H' α v‖ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ‖rawShort U H' α v‖ := by push_cast; ring

theorem norm_rawShort_tail_le (m n : ℕ) (α : ℝ) (v : E) :
    ‖∑ i ∈ Finset.range n, ephase (((m + i + 1 : ℕ) : ℝ) * α) • (⇑U)^[m + i + 1] v‖ ≤
      n * ‖v‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  calc ∑ i ∈ Finset.range n, ‖ephase (((m + i + 1 : ℕ) : ℝ) * α) • (⇑U)^[m + i + 1] v‖
      = ∑ i ∈ Finset.range n, ‖v‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, norm_ephase, one_mul, norm_iterate_isometry]
    _ = n * ‖v‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem norm_ephase_sub_le (x y : ℝ) : ‖ephase x - ephase y‖ ≤ 2 * π * |x - y| := by
  have e : ephase x - ephase y = ephase y * (ephase (x - y) - 1) := by
    rw [mul_sub, ← ephase_add, mul_one]; ring_nf
  rw [e, norm_mul, norm_ephase, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (x - y))
  have e2 : ephase (x - y) = Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ)) := by
    rw [ephase, mul_comm]
  rw [e2]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem norm_rawShort_sub_le (H' : ℕ) (α β : ℝ) (v : E) :
    ‖rawShort U H' α v - rawShort U H' β v‖ ≤ H' * (2 * π * H' * |α - β|) * ‖v‖ := by
  rw [rawShort, rawShort, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range H', ‖ephase (((i + 1 : ℕ) : ℝ) * α) • (⇑U)^[i + 1] v -
        ephase (((i + 1 : ℕ) : ℝ) * β) • (⇑U)^[i + 1] v‖
      ≤ ∑ i ∈ Finset.range H', (2 * π * H' * |α - β|) * ‖v‖ := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← sub_smul, norm_smul, norm_iterate_isometry]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_ephase_sub_le _ _).trans ?_
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ H' := by
          exact_mod_cast (Finset.mem_range.mp hi)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ))]
        have h2 : (0 : ℝ) ≤ 2 * π * |α - β| := by positivity
        have := mul_le_mul_of_nonneg_left hi' h2
        linarith
    _ = H' * (2 * π * H' * |α - β|) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Blocks of length `H'` and change of frequency:
`‖L_{H,α}v‖ ≤ ‖L_{H',β}v‖ + (2πH'|α − β| + H'/H)‖v‖`. -/
theorem norm_shortOp_le (H H' : ℕ) (hH' : 1 ≤ H') (hHH : H' ≤ H) (α β : ℝ) (v : E) :
    ‖(H : ℂ)⁻¹ • rawShort U H α v‖ ≤ ‖(H' : ℂ)⁻¹ • rawShort U H' β v‖ +
      (2 * π * H' * |α - β| + (H' : ℝ) / H) * ‖v‖ := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hH'0 : (0 : ℝ) < H' := by exact_mod_cast hH'
  set k := H / H' with hk
  have hkH : k * H' ≤ H := Nat.div_mul_le_self H H'
  have hrem : H - k * H' < H' := by
    have := Nat.mod_lt H (by omega : H' > 0)
    have e := Nat.div_add_mod H H'
    rw [← hk] at e
    have : H - k * H' = H % H' := by
      rw [mul_comm] at e; omega
    omega
  have hsplit := rawShort_add U (k * H') (H - k * H') α v
  rw [show k * H' + (H - k * H') = H by omega] at hsplit
  have h1 := norm_rawShort_mul_le U H' k α v
  have h2 := norm_rawShort_tail_le U (k * H') (H - k * H') α v
  have h3 := norm_rawShort_sub_le U H' α β v
  have hkH' : (k : ℝ) * H' ≤ H := by exact_mod_cast hkH
  have hremR : ((H - k * H' : ℕ) : ℝ) ≤ H' := by exact_mod_cast hrem.le
  have hnv := norm_nonneg v
  have hab := abs_nonneg (α - β)
  have hA : ‖rawShort U H' α v‖ ≤ ‖rawShort U H' β v‖ + H' * (2 * π * H' * |α - β|) * ‖v‖ := by
    have := norm_sub_norm_le (rawShort U H' α v) (rawShort U H' β v)
    linarith
  rw [norm_smul, norm_smul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
    hsplit]
  have hB : ‖rawShort U (k * H') α v + ∑ i ∈ Finset.range (H - k * H'),
      ephase (((k * H' + i + 1 : ℕ) : ℝ) * α) • (⇑U)^[k * H' + i + 1] v‖ ≤
      k * (‖rawShort U H' β v‖ + H' * (2 * π * H' * |α - β|) * ‖v‖) + H' * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 := mul_le_mul_of_nonneg_left hA hk0
    have h5 := mul_le_mul_of_nonneg_right hremR hnv
    linarith
  have hβ := norm_nonneg (rawShort U H' β v)
  rw [inv_mul_le_iff₀ hH0]
  calc _ ≤ k * (‖rawShort U H' β v‖ + H' * (2 * π * H' * |α - β|) * ‖v‖) + H' * ‖v‖ := hB
    _ = (k * H') * ((H' : ℝ)⁻¹ * ‖rawShort U H' β v‖ + 2 * π * H' * |α - β| * ‖v‖) +
          H' * ‖v‖ := by field_simp
    _ ≤ H * ((H' : ℝ)⁻¹ * ‖rawShort U H' β v‖ + 2 * π * H' * |α - β| * ‖v‖) + H' * ‖v‖ := by
        gcongr
    _ = H * ((H' : ℝ)⁻¹ * ‖rawShort U H' β v‖ +
          (2 * π * H' * |α - β| + (H' : ℝ) / H) * ‖v‖) := by field_simp; ring

theorem norm_rawShort_le (H : ℕ) (α : ℝ) (v : E) : ‖rawShort U H α v‖ ≤ H * ‖v‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  calc ∑ i ∈ Finset.range H, ‖ephase (((i + 1 : ℕ) : ℝ) * α) • (⇑U)^[i + 1] v‖
      = ∑ i ∈ Finset.range H, ‖v‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, norm_ephase, one_mul, norm_iterate_isometry]
    _ = H * ‖v‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Blocks

/-! ### From rational frequencies to the major arcs -/

theorem shortSum_eq_rawShort {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    (H : ℕ) (α : ℝ) (V : Lp ℂ 2 ξ) :
    ∑ j ∈ Finset.range H, shortCoeff H α j • (⇑(koopman hS))^[j + 1] V =
      (H : ℂ)⁻¹ • rawShort (koopman hS) H α V := by
  rw [rawShort, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [shortCoeff, ephase, mul_assoc]

/-- Real-variable facts for the block length `H' = ⌊H/W²⌋`, `W = (log H)^{1/10} ≥ 2`. -/
theorem major_block_facts (H : ℕ) (w : ℝ) (hw : 2 ≤ w) (hL : Real.log H = w ^ 10)
    (hH : 1 ≤ H) :
    (⌊(H : ℝ) / w ^ 2⌋₊ : ℝ) * w ^ 2 ≤ H ∧ Real.sqrt H ≤ ⌊(H : ℝ) / w ^ 2⌋₊ ∧
      w ^ 10 / 2 ≤ Real.log (⌊(H : ℝ) / w ^ 2⌋₊ : ℕ) ∧ 2 ≤ ⌊(H : ℝ) / w ^ 2⌋₊ := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hw2 : 0 < w ^ 2 := by positivity
  set L := Real.log (H : ℝ) with hLdef
  have hHexp : (H : ℝ) = Real.exp L := (Real.exp_log hH0).symm
  have hsqrtH : Real.sqrt (H : ℝ) = Real.exp (L / 2) := by
    rw [hHexp, show Real.exp L = Real.exp (L / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
    exact Real.sqrt_sq (Real.exp_pos _).le
  have hexp1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
    have := Real.add_one_le_exp (L / 2); linarith
  have hw8 : 2 * w ^ 2 ≤ w ^ 10 := by
    have : (2 : ℝ) ≤ w ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num) hw 8]
    nlinarith
  have hs1 : w ^ 2 + 1 ≤ Real.sqrt H := by rw [hsqrtH]; nlinarith
  have hsH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
  have hfl1 : (⌊(H : ℝ) / w ^ 2⌋₊ : ℝ) ≤ H / w ^ 2 := Nat.floor_le (by positivity)
  have hfl2 : (H : ℝ) / w ^ 2 - 1 < ⌊(H : ℝ) / w ^ 2⌋₊ := Nat.sub_one_lt_floor _
  have hbig : Real.sqrt H ≤ (H : ℝ) / w ^ 2 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hw2]
    nlinarith [Real.sqrt_nonneg (H : ℝ)]
  have h2 : Real.sqrt H ≤ ⌊(H : ℝ) / w ^ 2⌋₊ := by linarith
  refine ⟨?_, h2, ?_, ?_⟩
  · calc (⌊(H : ℝ) / w ^ 2⌋₊ : ℝ) * w ^ 2 ≤ (H / w ^ 2) * w ^ 2 :=
          mul_le_mul_of_nonneg_right hfl1 hw2.le
      _ = H := by field_simp
  · have hpos : 0 < Real.sqrt H := by linarith
    calc w ^ 10 / 2 = Real.log (Real.sqrt H) := by
          rw [Real.log_sqrt hH0.le, ← hLdef, hL]
      _ ≤ Real.log (⌊(H : ℝ) / w ^ 2⌋₊ : ℕ) := Real.log_le_log hpos h2
  · have : (2 : ℝ) ≤ ⌊(H : ℝ) / w ^ 2⌋₊ := by nlinarith
    exact_mod_cast this

end

end GelfondSarnak.Morphic
