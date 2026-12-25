import GelfondSarnak.SpectralGap.OpCone
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The stable subspace has finite codimension

Paper: e:operator. Every finite-dimensional subspace meeting the stable subspace `N`
trivially has dimension at most `dim X`; hence `Nᗮ` is finite-dimensional. We also set up the
orthogonal projection `Opπ` onto `Nᗮ` (with kernel `N`) and the induced map `OpF = Opπ ∘ L`,
which satisfies `Opπ ∘ L ^ n = OpF ^ n ∘ Opπ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology Module

namespace OpConeData

section Dim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : OpConeData E)

/-- If `P (L ^ n g) = 0`, the orbit of `g` stays outside the cone up to time `n`, so it decays. -/
theorem Op_decay_of_P_zero {g : E} {n : ℕ} (h : D.P ((D.L ^ n) g) = 0) {m : ℕ} (hm : m ≤ n) :
    ‖(D.L ^ m) g‖ ≤ D.C * D.β ^ m * ‖g‖ := by
  apply D.decay_bound
  intro k hk hin
  have h1 := D.inside_iterate hin (n - k)
  rw [show k + (n - k) = n by omega] at h1
  have := D.pos_of_inside h1
  rw [h, norm_zero] at this
  exact lt_irrefl _ this

/-- Paper: e:operator (dimension count). A finite-dimensional subspace meeting `N` trivially
has dimension at most `dim X`. -/
theorem Op_finrank_le (V : Submodule ℂ E) [FiniteDimensional ℂ V] (hV : V ⊓ D.N = ⊥) :
    finrank ℂ V ≤ finrank ℂ D.X := by
  have := D.finX
  by_contra hlt
  push Not at hlt
  have hex : ∀ n : ℕ, ∃ g : V, ‖g‖ = 1 ∧ D.P ((D.L ^ n) (g : E)) = 0 := by
    intro n
    let T : V →ₗ[ℂ] D.X :=
      { toFun := fun g => ⟨D.P ((D.L ^ n) (g : E)), D.mem_X _⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp }
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hlt)
    refine ⟨(‖g‖⁻¹ : ℂ) • g, norm_smul_inv_norm hg0, ?_⟩
    have hT : T g = 0 := hg
    have hT' : D.P ((D.L ^ n) (g : E)) = 0 := congrArg Subtype.val hT
    show D.P ((D.L ^ n) ((‖g‖⁻¹ : ℂ) • (g : E))) = 0
    rw [map_smul, map_smul, hT', smul_zero]
  let t : ℕ → Set V := fun n =>
    {u : V | ‖u‖ = 1 ∧ ∀ m, m ≤ n → ‖(D.L ^ m) (u : E)‖ ≤ D.C * D.β ^ m}
  have htcl : ∀ n, IsClosed (t n) := by
    intro n
    simp only [t, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
    exact continuous_norm.comp ((D.L ^ m).continuous.comp continuous_subtype_val)
  have htn : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨g, hg1, hg⟩ := hex n
    refine ⟨g, hg1, fun m hm => ?_⟩
    have := D.Op_decay_of_P_zero hg hm
    rwa [Submodule.norm_coe, hg1, mul_one] at this
  have htd : ∀ n, t (n + 1) ⊆ t n := fun n u hu => ⟨hu.1, fun m hm => hu.2 m (by omega)⟩
  have ht0 : IsCompact (t 0) :=
    (isCompact_sphere (0 : V) 1).of_isClosed_subset (htcl 0) fun u hu => by simpa using hu.1
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn ht0 htcl
  rw [Set.mem_iInter] at hg
  have hbd : BddAbove (Set.range fun n : ℕ => ‖(D.L ^ n) (g : E)‖) := by
    refine ⟨D.C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := (hg n).2 n le_rfl
    have h2 : D.β ^ n ≤ 1 := pow_le_one₀ D.β_pos.le D.β_lt_one.le
    have h3 := D.C_pos
    nlinarith
  have hN := D.bdd_mem_N hbd
  have hmem : (g : E) ∈ V ⊓ D.N := ⟨g.2, hN⟩
  rw [hV, Submodule.mem_bot] at hmem
  have h1 := (hg 0).1
  rw [← Submodule.norm_coe, hmem, norm_zero] at h1
  exact zero_ne_one h1

end Dim

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : OpConeData E)

instance Op_hasOrthogonalProjection_N : D.N.HasOrthogonalProjection := by
  have := D.isClosed_N.completeSpace_coe
  infer_instance

/-- Paper: e:operator. The orthogonal complement of the stable subspace is
finite-dimensional. -/
theorem Op_finiteDimensional_orth : FiniteDimensional ℂ D.Nᗮ := by
  have := D.finX
  show Module.Finite ℂ D.Nᗮ
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := finrank ℂ D.X) fun s hs => ?_)
    (Cardinal.natCast_lt_aleph0)
  let v : s → E := fun i => ((i : D.Nᗮ) : E)
  have hv : LinearIndependent ℂ v := hs.map' D.Nᗮ.subtype (Submodule.ker_subtype _)
  have hle : Submodule.span ℂ (Set.range v) ≤ D.Nᗮ :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (i : D.Nᗮ).2)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have h1 := finrank_span_eq_card hv
  have h2 := D.Op_finrank_le (Submodule.span ℂ (Set.range v)) (by
    rw [eq_bot_iff]
    intro x hx
    have h := D.N.inf_orthogonal_eq_bot
    rw [eq_bot_iff] at h
    exact h ⟨hx.2, hle hx.1⟩)
  rw [h1] at h2
  simpa using h2

/-- The orthogonal projection onto `Nᗮ`, with kernel `N`. -/
def Opπ : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - D.N.starProjection

theorem Opπ_apply (x : E) : D.Opπ x = x - D.N.starProjection x := rfl

theorem Opπ_mem (x : E) : D.Opπ x ∈ D.Nᗮ := Submodule.sub_starProjection_mem_orthogonal x

theorem Op_sub_π_mem (x : E) : x - D.Opπ x ∈ D.N := by
  rw [Opπ_apply, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ x

theorem Opπ_of_mem_N {x : E} (hx : x ∈ D.N) : D.Opπ x = 0 := by
  rw [Opπ_apply, Submodule.starProjection_eq_self_iff.2 hx, sub_self]

theorem Opπ_of_mem_orth {x : E} (hx : x ∈ D.Nᗮ) : D.Opπ x = x := by
  rw [Opπ_apply, (D.N.starProjection_apply_eq_zero_iff).2 hx, sub_zero]

theorem Op_mem_N_of_π_eq_zero {x : E} (hx : D.Opπ x = 0) : x ∈ D.N := by
  have := D.Op_sub_π_mem x
  rwa [hx, sub_zero] at this

theorem Op_norm_sub_π_le (x : E) : ‖x - D.Opπ x‖ ≤ ‖x‖ := by
  rw [Opπ_apply, sub_sub_cancel]
  exact Submodule.norm_starProjection_apply_le _ x

theorem Op_norm_π_le (x : E) : ‖D.Opπ x‖ ≤ 2 * ‖x‖ := by
  have h := D.Op_norm_sub_π_le x
  calc ‖D.Opπ x‖ = ‖x - (x - D.Opπ x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖x‖ + ‖x - D.Opπ x‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ := by linarith

theorem Opπ_eq_zero_iff (x : E) : D.Opπ x = 0 ↔ x ∈ D.N :=
  ⟨D.Op_mem_N_of_π_eq_zero, D.Opπ_of_mem_N⟩

/-- The induced map `π ∘ L`. -/
def OpF : E →L[ℂ] E := D.Opπ ∘L D.L

theorem OpF_apply (x : E) : D.OpF x = D.Opπ (D.L x) := rfl

theorem Opπ_L (x : E) : D.Opπ (D.L x) = D.OpF (D.Opπ x) := by
  have h : D.L x = D.L (D.Opπ x) + D.L (x - D.Opπ x) := by
    rw [← map_add, add_sub_cancel]
  rw [OpF_apply, h, map_add, D.Opπ_of_mem_N (D.L_mem_N (D.Op_sub_π_mem x)), add_zero]

theorem Opπ_L_pow (n : ℕ) (x : E) : D.Opπ ((D.L ^ n) x) = (D.OpF ^ n) (D.Opπ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, D.Opπ_L, ih, pow_succ',
        ContinuousLinearMap.mul_apply]

theorem OpF_mem_orth (x : E) : D.OpF x ∈ D.Nᗮ := D.Opπ_mem _

/-- `π ∘ L` is injective on `Nᗮ`. -/
theorem OpF_injOn {x : E} (hx : x ∈ D.Nᗮ) (h : D.OpF x = 0) : x = 0 := by
  have h1 : x ∈ D.N := D.mem_N_of_L_mem (D.Op_mem_N_of_π_eq_zero h)
  have h2 := D.N.inf_orthogonal_eq_bot
  rw [eq_bot_iff] at h2
  exact (Submodule.mem_bot ℂ).1 (h2 ⟨h1, hx⟩)

end Hilbert

end OpConeData

end GelfondSarnak.Spectral
