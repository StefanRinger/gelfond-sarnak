import GelfondSarnak.MorphicInputs.OAIGraph

/-!
# The statement of OAI Theorem 13.3 (High trace)

OAI = *Ordinary two-point correlations of multiplicative functions* (preprint, `openai/math`),
Sections 10, 13 and 17. Section 17 of the preprint derives Proposition 10.1
(`OAIDivisorGraphEstimate`) from Theorem 13.3; that derivation is formalized in
`GelfondSarnak/Morphic/OAITraceAssembly.lean`, and Theorem 13.3 is proved as `oaiHighTrace_holds`
in `GelfondSarnak/Morphic/OAIMainTermProof.lean`. This file fixes the objects of Theorem 13.3:

* `oaiQ B = Q_B = ∏_{p∈S} p` and the residue expectation `resAvg B f = E f` on `ℤ/Q_B ℤ`
  (Section 10: "We use the uniform probability space `ℤ/Q_Bℤ`");
* the vertex weight `oaiW B x = W(x) = ∏_{a∈{C,Z}} β_a^{−ω_a(x)}` with `β_C = (1 + A)^{−1}`,
  `β_Z = 1/2` (10.6);
* `oaiEll B = ℓ = 2⌊B⌋` (13.1);
* closed lines `((ε_i, d_i))_{i<ℓ}` with offsets `b_j = ∑_{i<j} ε_i h d_i` and `b_ℓ = 0`, and
  the normalized product `K_d(n) = ∏_i g_{d_i}(n + b_{i−1}, n + b_i)/W(n + b_{i−1})` (13.2).

`OAIHighTrace` is Theorem 13.3 in the form used by Section 17: there is a set `Y`, periodic
modulo `Q_B`, with `P(n ∉ Y) ≤ P₀^{−1/2}` (13.3 gives `P₀^{−1+o(1)}`) and
`∑_d |E K_d(n) ∏_{j=0}^{ℓ} 1_Y(n + b_j)| ≤ B^{−(1+c_*)ℓ}` (13.4). The absolute values inside
the sum are those used in (17.2) ("taking absolute values after each line's residue average");
the proof of Theorem 13.3 in Section 16 bounds exactly these absolute values ("the triangle
inequality bounds the absolute full expectation by `E_F R_d |E_{S∖F} K_d ∏_j 1_Y(n+b_j)|`").
The set `Y` of Definition 13.1 depends only on the family `D`, not on the cutoffs.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Filter
open scoped BigOperators

/-- `Q_B = ∏_{p∈S} p` (Section 10). -/
def oaiQ (B : ℝ) : ℕ := ∏ p ∈ bandSet B, p

/-- The residue expectation `E f = Q_B⁻¹ ∑_{0 ≤ n < Q_B} f(n)` on `ℤ/Q_B ℤ`. -/
def resAvg (B : ℝ) (f : ℤ → ℝ) : ℝ :=
  (oaiQ B : ℝ)⁻¹ * ∑ n ∈ Finset.range (oaiQ B), f n

/-- (10.6) The vertex weight `W(x) = ∏_a β_a^{−ω_a(x)}`, `β_C = (1 + A)^{−1}`, `β_Z = 1/2`. -/
def oaiW (B : ℝ) (x : ℤ) : ℝ :=
  (∏ p ∈ coreBand B, if (p : ℤ) ∣ x then 1 + oaiA else 1) *
    ∏ p ∈ centerBand B, if (p : ℤ) ∣ x then (2 : ℝ) else 1

/-- (13.1) The trace length `ℓ = 2⌊B⌋`. -/
def oaiEll (B : ℝ) : ℕ := 2 * ⌊B⌋₊

/-- The sign `±1` encoded by a boolean. -/
def oaiSgn (b : Bool) : ℤ := if b then 1 else -1

/-- The signed step `ε_i h d_i` of a line. -/
def lineStep {n : ℕ} {D : Finset ℕ} (h : ℕ) (ε : Fin n → Bool) (e : Fin n → D) (i : Fin n) :
    ℤ :=
  oaiSgn (ε i) * (h : ℤ) * ((e i : ℕ) : ℤ)

/-- The offsets `b_j = ∑_{i<j} ε_i h d_i` (so `b_0 = 0`). -/
def lineOffset {n : ℕ} {D : Finset ℕ} (h : ℕ) (ε : Fin n → Bool) (e : Fin n → D) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), lineStep h ε e i

/-- (13.2) The normalized product `K_d(n) = ∏_i g_{d_i}(n + b_{i−1}, n + b_i)/W(n + b_{i−1})`
(indices shifted to start at `0`). -/
def lineKernel (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ} (w : ℕ → ℤ → ℝ) (ε : Fin n → Bool)
    (e : Fin n → D) (x : ℤ) : ℝ :=
  ∏ i : Fin n, edgeWeight B (e i) (w (e i)) (x + lineOffset h ε e i)
      (x + lineOffset h ε e ((i : ℕ) + 1)) / oaiW B (x + lineOffset h ε e i)

/-- Statement, proved as `oaiHighTrace_holds` in `Morphic/OAIMainTermProof.lean`
(literature: OAI, Theorem 13.3 "High trace", (13.3)–(13.4), in the form used in Section 17).
Fix `h ≥ 1, 1 < τ < 2, C₀ ≥ 1, T > 0`. For every sufficiently large `B` and every admissible
family `D` there is a set `Y ⊆ ℤ`, periodic modulo `Q_B`, with `P(n ∉ Y) ≤ P₀^{−1/2}` such
that for all permitted cutoffs `∑_{closed lines d of length ℓ} |E K_d(n) ∏_{j=0}^{ℓ} 1_Y(n +
b_j)| ≤ B^{−(1+c_*)ℓ}`. -/
def OAIHighTrace : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ τ : ℝ, 1 < τ → τ < 2 → ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ T : ℝ, 0 < T →
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∃ Y : Set ℤ, (∀ n : ℤ, n + (oaiQ B : ℤ) ∈ Y ↔ n ∈ Y) ∧
        resAvg B (Yᶜ.indicator fun _ => (1 : ℝ)) ≤ oaiP0 B ^ (-(1 / 2 : ℝ)) ∧
        ∀ w : ℕ → ℤ → ℝ, (∀ d ∈ D, IsPermittedCutoff B T d (w d)) →
          ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
            (if lineOffset h ε e (oaiEll B) = 0 then
              |resAvg B (fun n => lineKernel B h w ε e n *
                ∏ j ∈ Finset.range (oaiEll B + 1),
                  Y.indicator (fun _ => (1 : ℝ)) (n + lineOffset h ε e j))|
            else 0) ≤ B ^ (-(1 + oaiCstar) * (oaiEll B : ℝ))

end

end GelfondSarnak.MorphicInputs
