import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Cofinite

/-!
# Diagonal extraction

The compactness arguments of Barge's proof (limits `Ψ^{n_k}(S − t) → W`) are carried out on
*finite data*: at every radius `R` the local patch of a tiling takes finitely many values (Meyer
property), so a diagonal subsequence makes every local patch eventually constant; real offsets and
internal addresses converge along a further subsequence (Bolzano–Weierstrass).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

/-- Diagonal extraction: if for every `R` the values `f n R` range over a finite set, there is a
strictly monotone `φ` along which every `f (φ k) R` is eventually constant. -/
theorem exists_subseq_eventually_const {α : Type*} (f : ℕ → ℕ → α)
    (hf : ∀ R, (Set.range fun n => f n R).Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R, ∃ N, ∀ k, N ≤ k → f (φ k) R = f (φ N) R := by
  -- one extraction step: along any sequence `ψ`, `f (ψ ·) R` is constant on a subsequence
  have step : ∀ (ψ : ℕ → ℕ) (R : ℕ), ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ c, ∀ k, f (ψ (θ k)) R = c := by
    intro ψ R
    have : Finite (Set.range fun n => f n R) := (hf R).to_subtype
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber
      (fun k : ℕ => (⟨f (ψ k) R, ψ k, rfl⟩ : Set.range fun n => f n R))
    have hinf : Set.Infinite {k : ℕ | f (ψ k) R = y.1} := by
      have h' := Set.infinite_coe_iff.mp hy
      convert h' using 1
      ext k
      simp [Subtype.ext_iff]
    obtain ⟨θ, hθ, hθP⟩ :=
      Filter.extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr hinf)
    exact ⟨θ, hθ, y.1, hθP⟩
  choose θ hθ c hc using step
  -- the nested subsequences
  obtain ⟨ψ, hψ0, hψs⟩ : ∃ ψ : ℕ → ℕ → ℕ, ψ 0 = id ∧ ∀ R, ψ (R + 1) = ψ R ∘ θ (ψ R) R :=
    ⟨fun R => Nat.rec (motive := fun _ => ℕ → ℕ) id (fun R g => g ∘ θ g R) R, rfl,
      fun _ => rfl⟩
  have hψmono : ∀ R, StrictMono (ψ R) := by
    intro R
    induction R with
    | zero => rw [hψ0]; exact strictMono_id
    | succ R ih => rw [hψs]; exact ih.comp (hθ _ _)
  have hψfac : ∀ a b, a ≤ b → ∃ ρ : ℕ → ℕ, ψ b = ψ a ∘ ρ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact ⟨id, rfl⟩
    | succ b _ ih =>
      obtain ⟨ρ, hρ⟩ := ih
      exact ⟨ρ ∘ θ (ψ b) b, by rw [hψs, hρ]; rfl⟩
  refine ⟨fun k => ψ k k, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    show ψ k k < ψ (k + 1) (k + 1)
    rw [hψs]
    exact hψmono k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hθ (ψ k) k).id_le (k + 1)))
  · intro R
    refine ⟨R + 1, fun k hk => ?_⟩
    obtain ⟨ρ, hρ⟩ := hψfac (R + 1) k hk
    show f (ψ k k) R = f (ψ (R + 1) (R + 1)) R
    rw [hρ, hψs]
    simp only [Function.comp]
    rw [hc, hc]

/-- Diagonal extraction together with convergence of a bounded sequence in a proper space. -/
theorem exists_subseq_eventually_const_tendsto {α E : Type*} [MetricSpace E] [ProperSpace E]
    (f : ℕ → ℕ → α) (hf : ∀ R, (Set.range fun n => f n R).Finite) (g : ℕ → E) (c : E) (r : ℝ)
    (hg : ∀ n, dist (g n) c ≤ r) :
    ∃ (φ : ℕ → ℕ) (e : E), StrictMono φ ∧ (∀ R, ∃ N, ∀ k, N ≤ k → f (φ k) R = f (φ N) R) ∧
      Filter.Tendsto (g ∘ φ) Filter.atTop (nhds e) := by
  obtain ⟨φ₁, hφ₁, hconst⟩ := exists_subseq_eventually_const f hf
  obtain ⟨e, -, φ₂, hφ₂, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := c)
    (r := r)) (x := g ∘ φ₁) (fun n => Metric.mem_closedBall.mpr (hg (φ₁ n)))
  refine ⟨φ₁ ∘ φ₂, e, hφ₁.comp hφ₂, fun R => ?_, hlim⟩
  obtain ⟨N, hN⟩ := hconst R
  refine ⟨N, fun k hk => ?_⟩
  have h1 : N ≤ φ₂ k := le_trans hk (hφ₂.id_le k)
  have h2 : N ≤ φ₂ N := hφ₂.id_le N
  simp only [Function.comp]
  rw [hN _ h1, hN _ h2]

end GelfondSarnak.Barge
