import GelfondSarnak.PisotNumeration.CQNegStatement
import GelfondSarnak.PisotNumeration.CTorEndo

/-!
# The second reading `Φ` of `c:quadratic-cube`: algebra

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "Translation by
`u_k = (−β^k, 0)` changes the second reading by `𝓡u_k = (0, β^k) = (−β^{−k}, 0) (mod Γ)`.
In centre coordinates `z = M^{−k}y`, both readings `z, 𝓡z` therefore receive the displacement
`u = (−1, 0) (mod Γ)`."

For a quadratic unit `q` (`dimP β = 2`) a coordinate vector `l` is determined by its two real
embeddings `phys l = l₀ + l₁β` and `cqnC l = l₀ + l₁γ` (`cqn_vec_ext`). In these coordinates
`A` is `diag(β, γ)`, `M^{−1} = calgAinvN β` is `diag(β^{−1}, γ^{−1})` (for a unit), and
`𝓡 = cqnRefl q` is `(x, x') ↦ (−x', −x)`. For negative norm (`γ = −1/β`):

* `cqn_comm`: `A^n Φ = ε 𝓡 A^m` on the torus, `n + m = 3W + 1`, `ε = s(−1)^m`
  (the readings are reflected at the level `(3W+1)/2`);
* `cqn_phi_trans`: `Φ(π(physPoint(−β^{−n}))) = π(physPoint(−β^{−n₂}))` for `n + n₂ = 3W + 1`
  and `s = (−1)^n` (the paired displacement, by the lattice point `β^{−n₂} ∈ ℤ[β]`);
* `cqn_phi_vertex`, `cqn_phi_mp`: `Φ` is additive and Haar measure preserving.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable (q : CQuadData)

/-! ### Coordinates -/

theorem cqn_dim : dimP q.β = 2 := q.dimP_eq_two

/-- The index `0` (the coefficient of `1`). -/
def cqnI0 : Fin (dimP q.β) := ⟨0, by rw [cqn_dim]; norm_num⟩

/-- The index `1` (the coefficient of `β`). -/
def cqnI1 : Fin (dimP q.β) := ⟨1, by rw [cqn_dim]; norm_num⟩

@[simp] theorem cqnI0_val : (cqnI0 q : ℕ) = 0 := rfl
@[simp] theorem cqnI1_val : (cqnI1 q : ℕ) = 1 := rfl

theorem cqn_cases (k : Fin (dimP q.β)) : k = cqnI0 q ∨ k = cqnI1 q := by
  have hk : (k : ℕ) < dimP q.β := k.2
  have h2 := cqn_dim q
  rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem cqn_ne : cqnI0 q ≠ cqnI1 q := by
  intro h; have := congrArg Fin.val h; simp at this

theorem cqn_sum {M : Type*} [AddCommMonoid M] (f : Fin (dimP q.β) → M) :
    ∑ k, f k = f (cqnI0 q) + f (cqnI1 q) := by
  have : (Finset.univ : Finset (Fin (dimP q.β))) = {cqnI0 q, cqnI1 q} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cqn_cases q k
  rw [this, Finset.sum_pair (cqn_ne q)]

/-- The second real embedding `l₀ + l₁γ`. -/
def cqnC (l : Fin (dimP q.β) → ℝ) : ℝ := l (cqnI0 q) + l (cqnI1 q) * q.γ

theorem cqn_phys (l : Fin (dimP q.β) → ℝ) : phys q.β l = l (cqnI0 q) + l (cqnI1 q) * q.β := by
  unfold phys; rw [cqn_sum]; simp

theorem cqn_conjF (ψ : Emb q.β) (l : Fin (dimP q.β) → ℝ) :
    conjF q.β ψ l = (l (cqnI0 q) : ℂ) + (l (cqnI1 q) : ℂ) * ψ (gen q.β) := by
  unfold conjF; rw [cqn_sum]; simp

/-- Every nonreal embedding sends `β` to `γ`. -/
theorem cqn_emb_gen (ψ : Emb q.β) (hψ : ψ ≠ realEmb q.β) : ψ (gen q.β) = (q.γ : ℂ) := by
  have h := aeval_emb_gen ψ
  rw [q.minpoly_eq] at h
  simp only [CQuadData.poly, map_add, map_sub, map_mul, Polynomial.aeval_X_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, Int.coe_castRingHom] at h
  have hne : ψ (gen q.β) ≠ (q.β : ℂ) := fun h' => hψ (eq_realEmb_of_gen ψ h')
  have hs : (q.β : ℂ) + q.γ = q.a := by exact_mod_cast q.sum_eq
  have hm : (q.β : ℂ) * q.γ = q.σ := by exact_mod_cast q.mul_eq
  have hfac : (ψ (gen q.β) - q.β) * (ψ (gen q.β) - q.γ) = 0 := by
    linear_combination h - ψ (gen q.β) * hs + hm
  rcases mul_eq_zero.1 hfac with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hne
  · exact sub_eq_zero.1 h1

theorem cqn_conjC (ψ : Emb q.β) (hψ : ψ ≠ realEmb q.β) (l : Fin (dimP q.β) → ℝ) :
    conjF q.β ψ l = (cqnC q l : ℂ) := by
  rw [cqn_conjF, cqn_emb_gen q ψ hψ, cqnC]; push_cast; ring

theorem cqn_exists_emb : ∃ ψ : Emb q.β, ψ ≠ realEmb q.β := by
  have h : 1 < Fintype.card (Emb q.β) := by rw [card_emb, cqn_dim]; norm_num
  exact Fintype.exists_ne_of_one_lt_card h (realEmb q.β)

/-- A coordinate vector is determined by its two embeddings. -/
theorem cqn_vec_ext {l m : Fin (dimP q.β) → ℝ} (h1 : phys q.β l = phys q.β m)
    (h2 : cqnC q l = cqnC q m) : l = m := by
  refine eq_of_conjF fun ψ => ?_
  by_cases hψ : ψ = realEmb q.β
  · subst hψ; rw [conjF_realEmb, conjF_realEmb, h1]
  · rw [cqn_conjC q ψ hψ, cqn_conjC q ψ hψ, h2]

theorem cqnC_add (l m : Fin (dimP q.β) → ℝ) : cqnC q (l + m) = cqnC q l + cqnC q m := by
  unfold cqnC; simp only [Pi.add_apply]; ring

theorem cqnC_smul (t : ℝ) (l : Fin (dimP q.β) → ℝ) : cqnC q (t • l) = t * cqnC q l := by
  unfold cqnC; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem cqn_phys_smul (t : ℝ) (l : Fin (dimP q.β) → ℝ) : phys q.β (t • l) = t * phys q.β l := by
  rw [cqn_phys, cqn_phys]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem cqnC_physPoint (t : ℝ) : cqnC q (physPoint q.β t) = 0 := by
  obtain ⟨ψ, hψ⟩ := cqn_exists_emb q
  have h := conjF_physPoint ψ hψ t
  rw [cqn_conjC q ψ hψ] at h
  exact_mod_cast h

theorem cqnC_Amul (l : Fin (dimP q.β) → ℝ) : cqnC q (Amul l) = q.γ * cqnC q l := by
  obtain ⟨ψ, hψ⟩ := cqn_exists_emb q
  have h := conjF_Amul ψ l
  rw [cqn_conjC q ψ hψ, cqn_conjC q ψ hψ, cqn_emb_gen q ψ hψ] at h
  exact_mod_cast h

theorem cqn_phys_Amul_iter (n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    phys q.β (Amul^[n] l) = q.β ^ n * phys q.β l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', phys_Amul, ih, pow_succ]; ring

theorem cqnC_Amul_iter (n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    cqnC q (Amul^[n] l) = q.γ ^ n * cqnC q l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', cqnC_Amul, ih, pow_succ]; ring

/-! ### The real actions of `𝓡` and `M^{−1}` -/

/-- The real action of an integer matrix. -/
def cqnAct (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) (l : Fin (dimP q.β) → ℝ) :
    Fin (dimP q.β) → ℝ :=
  Matrix.mulVec (M.map (Int.cast : ℤ → ℝ)) l

theorem cqn_endo_proj (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (l : Fin (dimP q.β) → ℝ) : ctorEndo M (ctorProj l) = ctorProj (cqnAct q M l) :=
  ctorEndo_proj M l

theorem cqnAct_mul (M N : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) (l : Fin (dimP q.β) → ℝ) :
    cqnAct q (M * N) l = cqnAct q M (cqnAct q N l) := by
  unfold cqnAct
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem cqnAct_smul (s : ℤ) (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (l : Fin (dimP q.β) → ℝ) : cqnAct q (s • M) l = (s : ℝ) • cqnAct q M l := by
  unfold cqnAct
  have : (s • M).map (Int.cast : ℤ → ℝ) = (s : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
    ext i k; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [this, Matrix.smul_mulVec]

theorem cqnAct_refl_apply (l : Fin (dimP q.β) → ℝ) :
    cqnAct q (cqnRefl q) l (cqnI0 q) = -l (cqnI0 q) - q.a * l (cqnI1 q) ∧
      cqnAct q (cqnRefl q) l (cqnI1 q) = l (cqnI1 q) := by
  unfold cqnAct
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [cqn_sum, cqn_sum]
  constructor
  · simp [cqnRefl]; ring
  · simp [cqnRefl]

theorem cqn_phys_refl (l : Fin (dimP q.β) → ℝ) : phys q.β (cqnAct q (cqnRefl q) l) = -cqnC q l := by
  obtain ⟨h0, h1⟩ := cqnAct_refl_apply q l
  rw [cqn_phys, h0, h1, cqnC, CQuadData.γ]; ring

theorem cqnC_refl (l : Fin (dimP q.β) → ℝ) : cqnC q (cqnAct q (cqnRefl q) l) = -phys q.β l := by
  obtain ⟨h0, h1⟩ := cqnAct_refl_apply q l
  rw [cqnC, h0, h1, cqn_phys, CQuadData.γ]; ring

theorem cqn_calgN : calgNβ q.β = 1 := by
  unfold calgNβ
  rw [q.minpoly_eq]
  rcases q.hσ with h | h <;> simp [CQuadData.poly, h]

theorem cqn_Amul_Ainv (l : Fin (dimP q.β) → ℝ) : Amul (cqnAct q (calgAinvN q.β) l) = l := by
  rw [← calgA_map_mulVec]
  change cqnAct q (calgA q.β) (cqnAct q (calgAinvN q.β) l) = l
  rw [← cqnAct_mul, mul_calgAinvN, cqn_calgN]
  unfold cqnAct
  simp

theorem cqn_phys_Ainv (l : Fin (dimP q.β) → ℝ) :
    phys q.β (cqnAct q (calgAinvN q.β) l) = phys q.β l / q.β := by
  have h := phys_Amul (cqnAct q (calgAinvN q.β) l)
  rw [cqn_Amul_Ainv] at h
  field_simp [q.beta_pos.ne']
  linarith

theorem cqn_gamma_ne : q.γ ≠ 0 := by
  intro h; have := q.mul_eq; rw [h, mul_zero] at this
  rcases q.hσ with h' | h' <;> rw [h'] at this <;> norm_num at this

theorem cqnC_Ainv (l : Fin (dimP q.β) → ℝ) :
    cqnC q (cqnAct q (calgAinvN q.β) l) = cqnC q l / q.γ := by
  have h := cqnC_Amul q (cqnAct q (calgAinvN q.β) l)
  rw [cqn_Amul_Ainv] at h
  field_simp [cqn_gamma_ne q]
  linarith

theorem cqn_phys_Ainv_pow (n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    phys q.β (cqnAct q (calgAinvN q.β ^ n) l) = phys q.β l / q.β ^ n := by
  induction n with
  | zero => simp [cqnAct]
  | succ n ih => rw [pow_succ', cqnAct_mul, cqn_phys_Ainv, ih, pow_succ]; field_simp

theorem cqnC_Ainv_pow (n : ℕ) (l : Fin (dimP q.β) → ℝ) :
    cqnC q (cqnAct q (calgAinvN q.β ^ n) l) = cqnC q l / q.γ ^ n := by
  have hg := cqn_gamma_ne q
  induction n with
  | zero => simp [cqnAct]
  | succ n ih => rw [pow_succ', cqnAct_mul, cqnC_Ainv, ih, pow_succ]; field_simp

/-! ### `Φ` -/

theorem cqn_phys_phi (W : ℕ) (s : ℤ) (l : Fin (dimP q.β) → ℝ) :
    phys q.β (cqnAct q (s • (calgAinvN q.β ^ (3 * W + 1) * cqnRefl q)) l) =
      -(s : ℝ) * cqnC q l / q.β ^ (3 * W + 1) := by
  rw [cqnAct_smul, cqn_phys_smul, cqnAct_mul, cqn_phys_Ainv_pow, cqn_phys_refl]; ring

theorem cqnC_phi (W : ℕ) (s : ℤ) (l : Fin (dimP q.β) → ℝ) :
    cqnC q (cqnAct q (s • (calgAinvN q.β ^ (3 * W + 1) * cqnRefl q)) l) =
      -(s : ℝ) * phys q.β l / q.γ ^ (3 * W + 1) := by
  rw [cqnAct_smul, cqnC_smul, cqnAct_mul, cqnC_Ainv_pow, cqnC_refl]; ring

theorem cqn_phi_proj (W : ℕ) (s : ℤ) (l : Fin (dimP q.β) → ℝ) :
    cqnPhi q W s (ctorProj l) =
      ctorProj (cqnAct q (s • (calgAinvN q.β ^ (3 * W + 1) * cqnRefl q)) l) :=
  cqn_endo_proj q _ l

variable {q}

/-- Paper: c:quadratic-cube (the two readings are reflected). For negative norm,
`A^n Φ = ε 𝓡 A^m` with `n + m = 3W + 1` and `ε = s(−1)^m`. -/
theorem cqn_comm (hq : q.σ = -1) (W : ℕ) (s : ℤ) {n m : ℕ} (hnm : n + m = 3 * W + 1)
    (x : CTorV q.β) :
    (ctorA q.β)^[n] (cqnPhi q W s x) =
      ctorEndo ((s * (-1) ^ m) • cqnRefl q) ((ctorA q.β)^[m] x) := by
  obtain ⟨l, rfl⟩ := ctorProj_surjective x
  rw [cqn_phi_proj, ctorA_iterate_proj, ctorA_iterate_proj, cqn_endo_proj]
  congr 1
  have hb := q.beta_pos.ne'
  have hg : q.γ = -1 / q.β := q.neg_gamma hq
  have hbg : q.β * q.γ = -1 := by rw [hg]; field_simp
  refine cqn_vec_ext q ?_ ?_
  · rw [cqn_phys_Amul_iter, cqn_phys_phi, cqnAct_smul, cqn_phys_smul, cqn_phys_refl,
      cqnC_Amul_iter]
    push_cast
    have : q.γ ^ m * q.β ^ m = (-1) ^ m := by rw [← mul_pow, mul_comm, hbg]
    rw [← hnm, pow_add]
    field_simp
    have hpm : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((s : ℝ) * cqnC q l * (-1) ^ m) * this + ((s : ℝ) * cqnC q l) * hpm
  · rw [cqnC_Amul_iter, cqnC_phi, cqnAct_smul, cqnC_smul, cqnC_refl, cqn_phys_Amul_iter]
    push_cast
    have hg0 := cqn_gamma_ne q
    have : q.γ ^ m * q.β ^ m = (-1) ^ m := by rw [← mul_pow, mul_comm, hbg]
    rw [← hnm, pow_add]
    field_simp
    have hpm : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((s : ℝ) * phys q.β l * (-1) ^ m) * this + ((s : ℝ) * phys q.β l) * hpm

/-- Paper: c:quadratic-cube (the paired displacement). For negative norm, `n + n₂ = 3W + 1`
and `s = (−1)^n`: `Φ(π(physPoint(−β^{−n}))) = π(physPoint(−β^{−n₂}))`. -/
theorem cqn_phi_trans (hq : q.σ = -1) (W : ℕ) {n n₂ : ℕ} (hn : n + n₂ = 3 * W + 1) :
    cqnPhi q W ((-1) ^ n) (ctorProj (physPoint q.β (-(1 / q.β ^ n)))) =
      ctorProj (physPoint q.β (-(1 / q.β ^ n₂))) := by
  classical
  have hb := q.beta_pos.ne'
  have hg0 := cqn_gamma_ne q
  have hg : q.γ = -1 / q.β := q.neg_gamma hq
  have hbg : q.β * q.γ = -1 := by rw [hg]; field_simp
  set e₀ : Fin (dimP q.β) → ℤ := Pi.single (cqnI0 q) (-1) with he₀
  set mZ : Fin (dimP q.β) → ℤ := (calgAinvN q.β ^ n₂) *ᵥ e₀ with hmZ
  have hmR : (fun k => (mZ k : ℝ)) = cqnAct q (calgAinvN q.β ^ n₂) (fun k => (e₀ k : ℝ)) := by
    funext k
    simp only [hmZ, cqnAct, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  have he0p : phys q.β (fun k => (e₀ k : ℝ)) = -1 := by
    rw [cqn_phys]; simp [he₀, (cqn_ne q).symm]
  have he0c : cqnC q (fun k => (e₀ k : ℝ)) = -1 := by
    unfold cqnC; simp [he₀, (cqn_ne q).symm]
  rw [cqn_phi_proj, ← ctorProj_add_intVec _ mZ]
  congr 1
  refine cqn_vec_ext q ?_ ?_
  · rw [phys_add, cqn_phys_phi, cqnC_physPoint, phys_physPoint, hmR, cqn_phys_Ainv_pow, he0p]
    field_simp; ring
  · rw [cqnC_add, cqnC_phi, phys_physPoint, cqnC_physPoint, hmR, cqnC_Ainv_pow, he0c]
    have h1 : q.β ^ n * q.γ ^ n = (-1) ^ n := by rw [← mul_pow, hbg]
    rw [← hn, pow_add]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * h1

end GelfondSarnak.PisotNumeration
