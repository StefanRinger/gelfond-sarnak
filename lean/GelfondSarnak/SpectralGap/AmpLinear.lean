import GelfondSarnak.SpectralGap.Interface
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear algebra for the amplification of one strict moment

An irreducible characteristic polynomial makes every nonzero rational row cyclic, so no nonzero
integral row annihilates the Perron column. Iterates of a positive column under a primitive matrix
become projectively close to the Perron column, which gives the exact growth of every nonzero
integral frequency on an integral line (Paper: e:line-growth).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix
open Polynomial Filter Topology

variable {d : ℕ}

/-- The first `d` iterates of a nonzero row under a matrix with irreducible characteristic
polynomial are linearly independent. -/
theorem ampCyclic_linearIndependent (A : Matrix (Fin d) (Fin d) ℚ) (hA : Irreducible A.charpoly)
    (k : Fin d → ℚ) (hk : k ≠ 0) :
    LinearIndependent ℚ (fun i : Fin d => k ᵥ* A ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set f : ℚ[X] := ∑ i : Fin d, C (g i) * X ^ (i : ℕ) with hf
  have hcoeff : ∀ i : Fin d, f.coeff i = g i := by
    intro i
    rw [hf, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  have haev : k ᵥ* aeval A f = 0 := by
    rw [hf, map_sum, Matrix.vecMul_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.vecMul_smul]
  have hf0 : f = 0 := by
    by_contra hne
    have hdeg : f.natDegree < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        exact absurd (by simp [hf]) hne
      · refine (natDegree_sum_le_of_forall_le (n := d - 1) _ _ fun i _ => ?_).trans_lt
          (Nat.sub_lt h0 one_pos)
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hcop : IsCoprime A.charpoly f := by
      rw [hA.coprime_iff_not_dvd]
      intro hdvd
      have := natDegree_le_of_dvd hdvd hne
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      omega
    obtain ⟨a, b, hab⟩ := hcop
    apply hk
    have h1 := congrArg (fun q => k ᵥ* aeval A q) hab
    simp only [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one,
      Matrix.vecMul_one] at h1
    rw [← h1, ← map_mul, mul_comm, map_mul, ← Matrix.vecMul_vecMul, haev, Matrix.zero_vecMul]
  intro i
  rw [← hcoeff i, hf0, coeff_zero]

/-- Every nonzero row is cyclic for a matrix with irreducible characteristic polynomial. -/
theorem ampCyclic_span (A : Matrix (Fin d) (Fin d) ℚ) (hA : Irreducible A.charpoly)
    (k : Fin d → ℚ) (hk : k ≠ 0) :
    Submodule.span ℚ (Set.range fun i : Fin d => k ᵥ* A ^ (i : ℕ)) = ⊤ := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    exact absurd (Subsingleton.elim _ _) hk
  have : Nonempty (Fin d) := ⟨⟨0, h0⟩⟩
  exact (ampCyclic_linearIndependent A hA k hk).span_eq_top_of_card_eq_finrank (by simp)

/-- The incidence matrix over `ℝ`. -/
def ampRealIncidence (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℝ)

theorem ampRealIncidence_eq_rational (σ : Substitution (Fin d)) :
    ampRealIncidence σ = (rationalIncidence σ).map (algebraMap ℚ ℝ) := by
  ext i j
  simp [ampRealIncidence, rationalIncidence]

theorem ampMulVec_pow {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {θ : ℝ}
    (h : A *ᵥ v = θ • v) (n : ℕ) : A ^ n *ᵥ v = θ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul,
      pow_succ]

/-- Paper: e:torus-amplification. No nonzero rational row annihilates a nonzero real
eigencolumn. -/
theorem ampRow_dot_ne_zero (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)
    (θ : ℝ) (v : Fin d → ℝ) (hv : v ≠ 0) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (k : Fin d → ℚ) (hk : k ≠ 0) : (∑ i, (k i : ℝ) * v i) ≠ 0 := by
  intro h0
  apply hv
  -- the linear functional `x ↦ x · v`
  let L : (Fin d → ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun x => ∑ i, (x i : ℝ) * v i
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc, Rat.smul_def] }
  have hL : ∀ (x : Fin d → ℚ) (n : ℕ),
      L (x ᵥ* rationalIncidence σ ^ n) = θ ^ n * L x := by
    intro x n
    have h1 : ∀ y : Fin d → ℚ, L y = (fun i => ((y i : ℚ) : ℝ)) ⬝ᵥ v := fun y => rfl
    have h2 : (fun i => (((x ᵥ* rationalIncidence σ ^ n) i : ℚ) : ℝ)) =
        (fun i => ((x i : ℚ) : ℝ)) ᵥ* ampRealIncidence σ ^ n := by
      rw [ampRealIncidence_eq_rational, ← Matrix.map_pow]
      ext i
      simp [Matrix.vecMul, dotProduct]
    rw [h1, h1, h2, ← Matrix.dotProduct_mulVec, ampMulVec_pow hev, dotProduct_smul, smul_eq_mul]
  have hzero : L = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← ampCyclic_span _ hirr k hk, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hL]
    rw [show L k = 0 from h0, mul_zero]
  funext i
  have := congrArg (fun F => F (Pi.single i 1)) hzero
  have h2 : (∑ x, ((Pi.single i 1 : Fin d → ℚ) x : ℝ) * v x) = 0 := this
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at h2
  simpa using h2

/-! ### Projective contraction towards the Perron column -/

/-- Two-sided bounds of a column by multiples of the Perron column. -/
def AmpBetween (v x : Fin d → ℝ) (lo hi : ℝ) : Prop :=
  ∀ i, lo * v i ≤ x i ∧ x i ≤ hi * v i

theorem AmpBetween.mulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v x : Fin d → ℝ} {θ lo hi : ℝ} (hev : A *ᵥ v = θ • v) (h : AmpBetween v x lo hi) :
    AmpBetween v (A *ᵥ x) (lo * θ) (hi * θ) := by
  intro i
  have h1 : ∑ j, A i j * v j = θ * v i := congrFun hev i
  constructor
  · calc lo * θ * v i = ∑ j, A i j * (lo * v j) := by
          rw [mul_assoc, ← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hA i j)
  · calc (A *ᵥ x) i = ∑ j, A i j * x j := rfl
      _ ≤ ∑ j, A i j * (hi * v j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hA i j)
      _ = hi * θ * v i := by
          rw [mul_assoc, ← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- One application of a positive matrix contracts the gap of the two-sided bounds. -/
theorem AmpBetween.contract {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v x : Fin d → ℝ} (hv : ∀ i, 0 < v i) {θ lo hi δ : ℝ} (hev : A *ᵥ v = θ • v)
    (i₀ : Fin d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ i, δ * (θ * v i) ≤ A i i₀ * v i₀)
    (h : AmpBetween v x lo hi) :
    ∃ lo' hi', lo ≤ lo' ∧ hi' ≤ hi ∧ lo' ≤ hi' ∧ hi' - lo' = (1 - δ) * (hi - lo) ∧
      AmpBetween v (A *ᵥ x) (lo' * θ) (hi' * θ) := by
  classical
  set s := x i₀ / v i₀ with hs
  have hx : x i₀ = s * v i₀ := by rw [hs, div_mul_cancel₀ _ (hv i₀).ne']
  have hlo : lo ≤ s := by rw [hs, le_div_iff₀ (hv i₀)]; exact (h i₀).1
  have hhi : s ≤ hi := by rw [hs, div_le_iff₀ (hv i₀)]; exact (h i₀).2
  refine ⟨lo + δ * (s - lo), hi - δ * (hi - s), ?_, ?_, ?_, by ring, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  intro i
  have h1 : ∑ j, A i j * v j = θ * v i := congrFun hev i
  have hsplit : ∀ y : Fin d → ℝ, ∑ j, A i j * y j =
      A i i₀ * y i₀ + ∑ j ∈ Finset.univ.erase i₀, A i j * y j := fun y =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have hrest := hsplit v
  rw [h1] at hrest
  have hδi := hδ i
  constructor
  · have h2 : lo * ∑ j ∈ Finset.univ.erase i₀, A i j * v j ≤
        ∑ j ∈ Finset.univ.erase i₀, A i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (h j).1 (hA i j)
      linarith
    have h3 : (A *ᵥ x) i = A i i₀ * (s * v i₀) + ∑ j ∈ Finset.univ.erase i₀, A i j * x j := by
      rw [← hx]; exact hsplit x
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hδi (sub_nonneg.mpr hlo)
    linear_combination h2 + h4 + lo * hrest
  · have h2 : ∑ j ∈ Finset.univ.erase i₀, A i j * x j ≤
        hi * ∑ j ∈ Finset.univ.erase i₀, A i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (h j).2 (hA i j)
      linarith
    have h3 : (A *ᵥ x) i = A i i₀ * (s * v i₀) + ∑ j ∈ Finset.univ.erase i₀, A i j * x j := by
      rw [← hx]; exact hsplit x
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hδi (sub_nonneg.mpr hhi)
    linear_combination h2 + h4 - hi * hrest

/-- Paper: e:line-growth. The iterates of a positive column under a primitive incidence matrix
are asymptotically proportional to the Perron column, uniformly bounded below and above. -/
theorem ampPrimitive_between (σ : Substitution (Fin d)) (hprim : IsPrimitive σ) (θ : ℝ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (u : Fin d → ℝ) (hu : ∀ i, 0 < u i) (hd : 0 < d) :
    ∃ lo₀ hi₀ : ℝ, 0 < lo₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ lo hi : ℝ,
      lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧ hi - lo ≤ ε ∧
        AmpBetween v (ampRealIncidence σ ^ n *ᵥ u) (lo * θ ^ n) (hi * θ ^ n) := by
  classical
  have hθ0 : 0 < θ := by linarith
  set M := ampRealIncidence σ with hM
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j => by simp [hM, ampRealIncidence]
  obtain ⟨N, hN, hpos⟩ := hprim
  have hApos : ∀ i j, 0 < (M ^ N) i j := by
    intro i j
    have : (M ^ N) i j = ((incidenceMatrix σ ^ N) i j : ℝ) := by
      rw [hM, ampRealIncidence, ← Nat.coe_castRingHom, ← Matrix.map_pow]; rfl
    rw [this]
    exact_mod_cast hpos i j
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ
    (fun i => (M ^ N) i i₀ * v i₀ / (θ ^ N * v i)) hne
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_min_image Finset.univ (fun i => u i / v i) hne
  obtain ⟨i₃, -, hi₃⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i) hne
  set δ := min 1 ((M ^ N) i₁ i₀ * v i₀ / (θ ^ N * v i₁)) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (mul_pos (hApos _ _) (hv _))
    (mul_pos (pow_pos hθ0 _) (hv _)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ : ∀ i, δ * (θ ^ N * v i) ≤ (M ^ N) i i₀ * v i₀ := by
    intro i
    rw [← le_div_iff₀ (mul_pos (pow_pos hθ0 _) (hv _))]
    exact (min_le_right _ _).trans (hi₁ i (Finset.mem_univ _))
  set lo₀ := u i₂ / v i₂
  set hi₀ := u i₃ / v i₃
  have hstep : ∀ k : ℕ, ∃ lo hi : ℝ, lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧
      hi - lo = (1 - δ) ^ k * (hi₀ - lo₀) ∧
        AmpBetween v (M ^ (N * k) *ᵥ u) (lo * θ ^ (N * k)) (hi * θ ^ (N * k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨lo₀, hi₀, le_rfl, hi₂ i₃ (Finset.mem_univ _), le_rfl, by simp, ?_⟩
      intro i
      simp only [mul_zero, pow_zero, mul_one, Matrix.one_mulVec]
      exact ⟨(le_div_iff₀ (hv i)).mp (hi₂ i (Finset.mem_univ _)),
        (div_le_iff₀ (hv i)).mp (hi₃ i (Finset.mem_univ _))⟩
    | succ k ih =>
      obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := ih
      have hp : 0 < θ ^ (N * k) := pow_pos hθ0 _
      obtain ⟨lo', hi', g1, g2, g3, g4, g5⟩ := h5.contract (fun i j => (hApos i j).le) hv
        (ampMulVec_pow hev N) i₀ hδ0.le hδ1 hδ
      refine ⟨lo' / θ ^ (N * k), hi' / θ ^ (N * k), h1.trans ((le_div_iff₀ hp).mpr g1),
        div_le_div_of_nonneg_right g3 hp.le, ((div_le_iff₀ hp).mpr g2).trans h3, ?_, ?_⟩
      · rw [← sub_div, g4, pow_succ', mul_assoc, ← h4]
        field_simp
      · have hpw : M ^ (N * (k + 1)) *ᵥ u = M ^ N *ᵥ (M ^ (N * k) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, ← pow_add]; congr 2; ring
        rw [hpw]
        convert g5 using 1 <;>
        · rw [mul_add, mul_one, pow_add]
          field_simp
  have hθn : 0 < lo₀ := div_pos (hu _) (hv _)
  refine ⟨lo₀, hi₀, hθn, fun ε hε => ?_⟩
  have hlim : Tendsto (fun k : ℕ => (1 - δ) ^ k * (hi₀ - lo₀)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      (hi₀ - lo₀)
  obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  refine ⟨N * k, fun n hn => ?_⟩
  obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := hstep k
  refine ⟨lo, hi, h1, h2, h3, h4.le.trans hk, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simpa using h5
  | succ m ih =>
    have h6 := (ih (Nat.le_add_right _ _)).mulVec hMnn hev
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h6
    rw [← add_assoc, pow_succ θ, ← mul_assoc, ← mul_assoc]
    exact h6

/-- Paper: e:line-growth. Every nonzero integral frequency has exact growth rate `θ ^ n` on a
positive integral line. -/
theorem ampLineGrowth (σ : Substitution (Fin d)) (hprim : IsPrimitive σ) (θ : ℝ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (u : Fin d → ℝ) (hu : ∀ i, 0 < u i) (k : Fin d → ℝ) (hk : (∑ i, k i * v i) ≠ 0) :
    ∃ cm cp : ℝ, 0 < cm ∧ 0 < cp ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      cm * θ ^ n ≤ |∑ i, k i * (ampRealIncidence σ ^ n *ᵥ u) i| ∧
        |∑ i, k i * (ampRealIncidence σ ^ n *ᵥ u) i| ≤ cp * θ ^ n := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hk
    · exact h
  have hθ0 : 0 < θ := by linarith
  obtain ⟨lo₀, hi₀, hlo₀, H⟩ := ampPrimitive_between σ hprim θ hθ v hv hev u hu hd
  set P := |∑ i, k i * v i| with hP
  have hP0 : 0 < P := abs_pos.mpr hk
  set S := ∑ i, |k i| * v i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hv i).le
  obtain ⟨n₀, hn₀⟩ := H (P * lo₀ / (2 * (S + 1))) (by positivity)
  have hhi₀ : 0 < hi₀ := by
    obtain ⟨lo, hi, h1, h2, h3, -⟩ := hn₀ n₀ le_rfl
    linarith
  refine ⟨P * lo₀ / 2, S * hi₀ + 1, by positivity, by positivity, n₀, fun n hn => ?_⟩
  obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := hn₀ n hn
  have hp : 0 < θ ^ n := pow_pos hθ0 _
  set x := ampRealIncidence σ ^ n *ᵥ u
  constructor
  · have hdiff : |∑ i, k i * x i - lo * θ ^ n * ∑ i, k i * v i| ≤ S * ((hi - lo) * θ ^ n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hS, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [show k i * x i - lo * θ ^ n * (k i * v i) = k i * (x i - lo * θ ^ n * v i) by ring,
        abs_mul, mul_assoc |k i|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [(h5 i).1])]
      linarith [(h5 i).2]
    have h6 : S * (hi - lo) ≤ P * lo₀ / 2 := by
      calc S * (hi - lo) ≤ (S + 1) * (P * lo₀ / (2 * (S + 1))) := by
            refine mul_le_mul (by linarith) h4 (by linarith) (by linarith)
        _ = _ := by field_simp
    have h7 : |lo * θ ^ n * ∑ i, k i * v i| = lo * P * θ ^ n := by
      rw [abs_mul, abs_of_pos (by nlinarith [mul_pos hlo₀ hp] : 0 < lo * θ ^ n), ← hP]; ring
    have h8 := abs_sub_abs_le_abs_sub (lo * θ ^ n * ∑ i, k i * v i) (∑ i, k i * x i)
    rw [abs_sub_comm (lo * θ ^ n * ∑ i, k i * v i) (∑ i, k i * x i), h7] at h8
    have h9 : lo₀ * P ≤ lo * P := mul_le_mul_of_nonneg_right h1 hP0.le
    nlinarith
  · calc |∑ i, k i * x i| ≤ ∑ i, |k i| * v i * (hi₀ * θ ^ n) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hlo : 0 ≤ x i := le_trans
            (mul_nonneg (mul_nonneg (hlo₀.le.trans h1) hp.le) (hv i).le) (h5 i).1
          rw [abs_of_nonneg hlo]
          refine (h5 i).2.trans ?_
          have := mul_le_mul_of_nonneg_right h3 (mul_pos hp (hv i)).le
          linarith
      _ = S * hi₀ * θ ^ n := by rw [hS, ← Finset.sum_mul]; ring
      _ ≤ _ := by nlinarith

end GelfondSarnak.Spectral
