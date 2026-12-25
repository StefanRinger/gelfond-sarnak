import GelfondSarnak.ArithmeticTools.TwoSlopesScalarGap

/-!
# The two inputs of the scalar carry family

Paper, proof of Lemma `b:two-slopes`, scalar case: "Their scalar phases cancel on division by
the flat comparison. All nonreference contributions cancel by the same margin tests. At the full
vertex the quotient (or its conjugate) is `e(w(j+1)-w(j)-w(1))` with `w(q)=w(1)`."

For two control values `U_0, U_1 ≡ k (mod c)` the two inputs of the carry family have the same
outgoing carries at every label and vertex, and their phases differ by
`(-1)^a((W(U_1+1) - W(U_1)) - (W(U_0+1) - W(U_0)))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-- Paper, proof of `b:two-slopes`, scalar carry family: the two inputs with control values
`U_0, U_1` have common outgoing carries, and their phases differ only by the full-vertex
increments of the reference label. -/
theorem ts_scalar_pair {q : ℕ} {O : Type*} [Fintype O] (σ : SlopeProfile O) (hq : 2 ≤ q)
    {a : ℕ} (ha : 1 ≤ a) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (hw : w 0 = 0) (hwf : ∀ o, wf o 0 = 0)
    {ell len R b : ℕ} (hb : b = ell + (len + 1) + R)
    {k h A e₀ : ℕ} (hA : A + σ.main * (a + 3) * a = q ^ ell)
    (he₀ : σ.main * e₀ = A + q ^ ell * k + h) (hh : h < σ.main)
    (hroom : σ.main + slopeCarryBound a σ.main < q ^ ell)
    {U₀ U₁ : ℕ} (hU₀ : σ.main * (U₀ / σ.main) + k = U₀) (hU₁ : σ.main * (U₁ / σ.main) + k = U₁)
    (hU₀lt : U₀ < q ^ len) (hU₁lt : U₁ < q ^ len)
    (v : ℕ) (D : O → Fin (q ^ b)) (state : TSScalarConfig σ a)
    (hmargin : ∀ o, ((D o).val + σ.foreign o * e₀) % q ^ ell +
      (σ.main * (a + 3) * a + slopeCarryBound a σ.main) < q ^ ell)
    (htop : ∀ o, (((D o).val + σ.foreign o * e₀) / q ^ ell / q ^ (len + 1) +
      σ.foreign o * v) % q ^ R + 1 < q ^ R)
    (ν₀ ν₁ : CarryInput a (q ^ b))
    (hν₀ : ν₀.1.val = v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U₀ / σ.main))
    (hν₁ : ν₁.1.val = v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U₁ / σ.main))
    (hν₀' : ∀ i, (ν₀.2 i).val = a + 3) (hν₁' : ∀ i, (ν₁.2 i).val = a + 3) :
    tsScalarStep σ (pow_pos (by omega : 0 < q) b) state D ν₁ =
        tsScalarStep σ (pow_pos (by omega : 0 < q) b) state D ν₀ ∧
      tsScalarPhase σ hq w wf b state D ν₁ - tsScalarPhase σ hq w wf b state D ν₀ =
        (-1 : ℝ) ^ a * ((weightedDigitSum q w (U₁ + 1) - weightedDigitSum q w U₁) -
          (weightedDigitSum q w (U₀ + 1) - weightedDigitSum q w U₀)) := by
  have hr (ω : CubeVertex a) : (state.1 ω).val ≤ slopeCarryBound a σ.main :=
    Nat.le_of_lt_succ (state.1 ω).isLt
  have hr' (o : O) (ω : CubeVertex a) : (state.2 o ω).val ≤ slopeCarryBound a σ.main :=
    Nat.le_of_lt_succ (state.2 o ω).isLt
  have hm₀ (ω : CubeVertex a) := ts_scalar_main_vertex hq w hw hb hA he₀ hh hroom hU₀ hU₀lt hν₀
    (fun i => (ν₀.2 i).val) hν₀' (hr ω) ω
  have hm₁ (ω : CubeVertex a) := ts_scalar_main_vertex hq w hw hb hA he₀ hh hroom hU₁ hU₁lt hν₁
    (fun i => (ν₁.2 i).val) hν₁' (hr ω) ω
  have hf₀ (o : O) (ω : CubeVertex a) := ts_scalar_foreign_vertex hq (wf o) (hwf o)
    (σ.foreign_le o) hb hU₀lt hν₀ (fun i => (ν₀.2 i).val) hν₀' (hr' o ω) (hmargin o) (htop o) ω
  have hf₁ (o : O) (ω : CubeVertex a) := ts_scalar_foreign_vertex hq (wf o) (hwf o)
    (σ.foreign_le o) hb hU₁lt hν₁ (fun i => (ν₁.2 i).val) hν₁' (hr' o ω) (hmargin o) (htop o) ω
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · funext ω
      apply Fin.ext
      change slopeTotal σ.main ν₁.1.val (fun i => (ν₁.2 i).val) 0 (state.1 ω).val ω / q ^ b =
        slopeTotal σ.main ν₀.1.val (fun i => (ν₀.2 i).val) 0 (state.1 ω).val ω / q ^ b
      rw [(hm₁ ω).1, (hm₀ ω).1]
    · funext o ω
      apply Fin.ext
      change slopeTotal (σ.foreign o) ν₁.1.val (fun i => (ν₁.2 i).val) (D o).val
          (state.2 o ω).val ω / q ^ b =
        slopeTotal (σ.foreign o) ν₀.1.val (fun i => (ν₀.2 i).val) (D o).val
          (state.2 o ω).val ω / q ^ b
      rw [(hf₁ o ω).1, (hf₀ o ω).1]
  · have hW : ∀ L n, tsWordWeight w (fixedLSDWord (by omega : 0 < q) L n) =
        weightedDigitSum q w (n % q ^ L) := tsWordWeight_fixedLSDWord hq w hw
    have hWf : ∀ o L n, tsWordWeight (wf o) (fixedLSDWord (by omega : 0 < q) L n) =
        weightedDigitSum q (wf o) (n % q ^ L) := fun o => tsWordWeight_fixedLSDWord hq (wf o) (hwf o)
    unfold tsScalarPhase
    rw [← Finset.sum_sub_distrib]
    rw [← ts_alternating_sum ha
      ((weightedDigitSum q w U₁ - weightedDigitSum q w U₀) +
        ∑ o, (weightedDigitSum q (wf o)
            ((q ^ (len + 1) * (σ.foreign o * v) + σ.foreign o * (U₁ / σ.main) +
              ((D o).val + σ.foreign o * e₀) / q ^ ell) % q ^ ((len + 1) + R)) -
          weightedDigitSum q (wf o)
            ((q ^ (len + 1) * (σ.foreign o * v) + σ.foreign o * (U₀ / σ.main) +
              ((D o).val + σ.foreign o * e₀) / q ^ ell) % q ^ ((len + 1) + R))))]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_sub]
    congr 1
    simp only [tsWord, hW, hWf]
    rw [(hm₁ ω).2, (hm₀ ω).2]
    simp only [fun o => (hf₁ o ω).2, fun o => (hf₀ o ω).2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases hω : ω = Finset.univ
    · simp only [hω, ↓reduceIte]
      ring
    · simp only [hω, ↓reduceIte, add_zero]
      ring

end GelfondSarnak.ArithmeticTools
