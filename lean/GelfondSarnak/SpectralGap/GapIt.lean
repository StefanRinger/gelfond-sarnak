import GelfondSarnak.SpectralGap.GapTr

/-!
# Iterating the transfer operator on tensors with monomial vectors

Paper: e:transfer. If `L (τ(t) ⊗ h) = τ(s t) ⊗ h'` with the evaluation identity
`ĥ'(x) = Ψ(t, u x) ĥ(u x)`, then `L^n (τ(t₀) ⊗ h₀) = τ(s^n t₀) ⊗ h_n` and
`ĥ_n(x) = M_n(x) ĥ₀(u^n x)` with the ordered product
`M_n(x) = Ψ(s^{n-1} t₀, u x) Ψ(s^{n-2} t₀, u² x) ⋯ Ψ(t₀, u^n x)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] {d : ℕ}

/-- The matrix symbol `Ψ(t, y) = ∑_{c,e} t^c y^e B_{c e}` of the transfer operator
(Paper: e:transfer). -/
def gapItPsi (B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ) (t : S → ℂ) (y : U → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑' p : (S → ℕ) × (U → ℕ), gapMono t p.1 * gapMono y p.2 * B p.1 p.2 i j

/-- The iterated matrix symbol `M_n(x)` of `L^n` on tensors (Paper: e:transfer). -/
def gapItMat (B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ) (sv : S → ℂ) (uv : U → ℂ)
    (t0 : S → ℂ) : ℕ → (U → ℂ) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | n + 1, x => gapItPsi B (fun α => sv α ^ n * t0 α) (fun α => uv α * x α) *
      gapItMat B sv uv t0 n (fun α => uv α * x α)

omit [DecidableEq S] [Fintype S] [DecidableEq U] in
theorem gapIt_norm_pow_mul_lt {ι : Type} (sv t : ι → ℂ) (hs : ∀ α, ‖sv α‖ ≤ 1)
    (ht : ∀ α, ‖t α‖ < 1) (n : ℕ) (α : ι) : ‖sv α ^ n * t α‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc ‖sv α‖ ^ n * ‖t α‖ ≤ 1 * ‖t α‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hs α)) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact ht α

set_option linter.unusedSectionVars false in
/-- Iterating the transfer operator on tensors `τ(t₀) ⊗ h₀` (Paper: e:transfer). -/
theorem gap_iterate (sv : S → ℂ) (hs : ∀ α, ‖sv α‖ ≤ 1) (uv : U → ℂ) (hu : ∀ α, ‖uv α‖ ≤ 1)
    (B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ)
    (L : GapL2 (GapTrIdx S U d) →L[ℂ] GapL2 (GapTrIdx S U d))
    (hL : ∀ t : S → ℂ, (∀ α, ‖t α‖ < 1) → ∀ h : GapL2 ((U → ℕ) × Fin d),
      ∃ h' : GapL2 ((U → ℕ) × Fin d),
        L (gapTensor (gapTau t) h) = gapTensor (gapTau fun α => sv α * t α) h' ∧
        ∀ x : U → ℂ, (∀ α, ‖x α‖ < 1) → ∀ i,
          HasSum (fun b => gapMono x b * h' (b, i))
            (∑ j, (∑' p : (S → ℕ) × (U → ℕ), gapMono t p.1 *
                gapMono (fun α => uv α * x α) p.2 * B p.1 p.2 i j) *
              ∑' b, gapMono (fun α => uv α * x α) b * h (b, j)))
    (t0 : S → ℂ) (ht0 : ∀ α, ‖t0 α‖ < 1) (h0 : GapL2 ((U → ℕ) × Fin d)) (n : ℕ) :
    ∃ hn : GapL2 ((U → ℕ) × Fin d),
      (L ^ n) (gapTensor (gapTau t0) h0) = gapTensor (gapTau fun α => sv α ^ n * t0 α) hn ∧
      ∀ x : U → ℂ, (∀ α, ‖x α‖ < 1) → ∀ i,
        HasSum (fun b => gapMono x b * hn (b, i))
          (∑ j, gapItMat B sv uv t0 n x i j *
            ∑' b, gapMono (fun α => uv α ^ n * x α) b * h0 (b, j)) := by
  induction n with
  | zero =>
    refine ⟨h0, ?_, fun x hx i => ?_⟩
    · have : (fun α => sv α ^ 0 * t0 α) = t0 := funext fun α => by simp
      rw [this, pow_zero]; rfl
    · have hx' : (fun α => uv α ^ 0 * x α) = x := funext fun α => by simp
      simp only [gapItMat, hx', Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine Summable.hasSum ?_
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun b => ?_) ((gap_summable_norm_mono _ hx).mul_right ‖h0‖))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gapL2_norm_apply_le h0 _) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨hn, hLn, hev⟩ := ih
    obtain ⟨h', hL1, hev'⟩ := hL (fun α => sv α ^ n * t0 α)
      (gapIt_norm_pow_mul_lt sv t0 hs ht0 n) hn
    refine ⟨h', ?_, fun x hx i => ?_⟩
    · rw [pow_succ']
      change L ((L ^ n) (gapTensor (gapTau t0) h0)) = _
      rw [hLn, hL1]
      have : (fun α => sv α * (sv α ^ n * t0 α)) = fun α => sv α ^ (n + 1) * t0 α :=
        funext fun α => by ring
      rw [this]
    · have hy : ∀ α, ‖uv α * x α‖ < 1 := gapTr_norm_mul_lt uv x hu hx
      have key := hev' x hx i
      have hpow : (fun α => uv α ^ n * (uv α * x α)) = fun α => uv α ^ (n + 1) * x α :=
        funext fun α => by ring
      have htsum : ∀ j, ∑' b, gapMono (fun α => uv α * x α) b * hn (b, j) =
          ∑ k, gapItMat B sv uv t0 n (fun α => uv α * x α) j k *
            ∑' b, gapMono (fun α => uv α ^ (n + 1) * x α) b * h0 (b, k) := fun j => by
        rw [(hev (fun α => uv α * x α) hy j).tsum_eq, hpow]
      simp only [htsum] at key
      convert key using 1
      · simp only [gapItMat, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [gapItPsi]
        ring

end GelfondSarnak.Spectral
