import GelfondSarnak.Pisot.RayParam

/-!
# Every trial coordinate moves with the ray parameters (Appendix E, Lemma `d:low-boundary`)

"The matrix `U` has a nonzero column: a rational lattice vector with zero nonphysical embeddings
would represent the zero field element, whereas this ray direction is nonzero."

For the joint trial torus we need more: every coordinate `(i, k)` must depend on the parameters
`(β, …, β^{d−1}) n/M`, i.e. `η_k β^{−h}` must be irrational at every trial level `h`. For a
non-integral Pisot number `β^g` (`g ≥ 1`) is irrational (a rational power would give every
conjugate the modulus `β`), so for each `k` at most one level is exceptional
(`exists_level_irr`), and above it the rows of the ray matrix are nonzero (`ray_rows_nonzero`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A non-integral algebraic integer has degree at least two. -/
theorem two_le_dimP (hint : ∀ n : ℤ, (n : ℝ) ≠ β) : 2 ≤ dimP β := by
  rw [dimP_eq]
  have hpos := minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  by_contra hlt
  push Not at hlt
  have h1 : (minpoly ℤ β).natDegree = 1 := by omega
  have hmon := minpoly.monic (Fact.out : IsIntegral ℤ β)
  have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
  have hc1 : (minpoly ℤ β).coeff 1 = 1 := by
    have := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, h1] at this
  have hz := minpoly.aeval ℤ β
  rw [heq, hc1] at hz
  simp at hz
  apply hint (-(minpoly ℤ β).coeff 0)
  push_cast
  linarith

/-- For a non-integral Pisot number no positive power is rational. -/
theorem pow_ne_ratCast (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {g : ℕ} (hg : 0 < g)
    (q : ℚ) : β ^ g ≠ q := by
  intro h
  have hβ : 1 < β := hP.2.1
  have hcard : 1 < Fintype.card (Emb β) := by rw [card_emb]; have := two_le_dimP hint; omega
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card hcard (realEmb β)
  have hF : gen β ^ g = algebraMap ℚ (Fld β) q := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, coe_gen, h]
    rfl
  have hψq : ψ (gen β) ^ g = (q : ℂ) := by
    rw [← map_pow, hF, AlgHom.commutes]
    simp
  have hnorm : ‖ψ (gen β)‖ ^ g = β ^ g := by
    rw [← norm_pow, hψq, h]
    rw [show ((q : ℂ)) = (((q : ℝ)) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      ← h, abs_of_pos (pow_pos (by linarith) _)]
  have hlt := norm_emb_gen_lt_one hP ψ hψ
  have h1 : ‖ψ (gen β)‖ ^ g < 1 := pow_lt_one₀ (norm_nonneg _) hlt hg.ne'
  have h2 : 1 ≤ β ^ g := one_le_pow₀ hβ.le
  linarith

theorem eta_ne_zero (k : Fin (dimP β)) : eta β k ≠ 0 := by
  intro h
  have : (dualB β k : Fld β) = 0 := by
    apply Subtype.ext
    exact h
  exact (dualB β).ne_zero k this

/-- For each coordinate at most one level makes `η_k β^{−h}` rational. -/
theorem exists_level_irr (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) :
    ∃ H1 : ℕ, ∀ k : Fin (dimP β), ∀ h : ℕ, H1 ≤ h → ∀ q : ℚ, eta β k / β ^ h ≠ q := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hk : ∀ k : Fin (dimP β), ∃ Hk : ℕ, ∀ h : ℕ, Hk ≤ h → ∀ q : ℚ, eta β k / β ^ h ≠ q := by
    intro k
    by_cases hex : ∃ h0 : ℕ, ∃ q0 : ℚ, eta β k / β ^ h0 = q0
    · obtain ⟨h0, q0, hq0⟩ := hex
      refine ⟨h0 + 1, fun h hh q hq => ?_⟩
      have hq0ne : (q0 : ℝ) ≠ 0 := by
        rw [← hq0]; exact div_ne_zero (eta_ne_zero k) (pow_pos hβ0 _).ne'
      have hqne : (q : ℝ) ≠ 0 := by
        rw [← hq]; exact div_ne_zero (eta_ne_zero k) (pow_pos hβ0 _).ne'
      have e : β ^ (h - h0) = ((q0 / q : ℚ) : ℝ) := by
        have hpow : β ^ h = β ^ (h - h0) * β ^ h0 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        push_cast
        rw [← hq0, ← hq, hpow]
        have := eta_ne_zero k
        field_simp
      exact pow_ne_ratCast hP hint (by omega) _ e
    · push Not at hex
      exact ⟨0, fun h _ q => hex h q⟩
  choose Hk hHk using hk
  refine ⟨∑ k, Hk k, fun k h hh q => hHk k h (le_trans ?_ hh) q⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-- Above the exceptional levels every row of the ray matrix has a nonzero entry at some
nonconstant coordinate. -/
theorem ray_rows_nonzero (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {H1 : ℕ}
    (hH1 : ∀ k : Fin (dimP β), ∀ h : ℕ, H1 ≤ h → ∀ q : ℚ, eta β k / β ^ h ≠ q)
    {D : ℕ} (hD : 0 < D) {T : ℕ} (lev : Fin T → ℕ) (hlev : ∀ i, H1 ≤ lev i)
    {M : ℕ} (hM : 0 < M) {V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ}
    (hV : ∀ (s : ℝ) (i : Fin T), physPoint β (-(s / (D * β ^ lev i))) =
      fun k => ∑ j : Fin (dimP β), s * β ^ (j : ℕ) / M * (V i j k : ℝ))
    (i : Fin T) (k : Fin (dimP β)) : ∃ p : Fin (dimP β - 1), V i (succI p) k ≠ 0 := by
  by_contra hall
  push Not at hall
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have h1 := congrFun (hV 1 i) k
  set F : ℕ → ℝ := fun j => if hj : j < dimP β then 1 * β ^ j / M * (V i ⟨j, hj⟩ k : ℝ) else 0
    with hF
  have e1 : (∑ j : Fin (dimP β), 1 * β ^ (j : ℕ) / M * (V i j k : ℝ)) = ∑ j : Fin (dimP β), F j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hF, j.2]
  rw [e1, sum_fin_dimP_split F] at h1
  have e2 : ∑ p : Fin (dimP β - 1), F ((p : ℕ) + 1) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : (p : ℕ) + 1 < dimP β := by have := p.2; omega
    have := hall p
    simp only [hF, hp, ↓reduceDIte]
    have e : (⟨(p : ℕ) + 1, hp⟩ : Fin (dimP β)) = succI p := rfl
    rw [e, this]
    simp
  have hd0 : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  rw [e2, add_zero] at h1
  simp only [hF, hd0, ↓reduceDIte, pow_zero, one_mul] at h1
  unfold physPoint at h1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : 0 < β ^ lev i := pow_pos hβ0 _
  apply hH1 k (lev i) (hlev i) (-((D : ℚ) * (V i ⟨0, hd0⟩ k : ℚ) / M))
  push_cast
  have h2 : eta β k = -(D * β ^ lev i) * ((1 : ℝ) / M * (V i ⟨0, hd0⟩ k : ℝ)) := by
    rw [← h1]; field_simp
  rw [h2]
  field_simp

variable (β) in
/-- The joint trial point of the ray parameters `s`: `(i, k) ↦ ∑_p V_{i,p+1,k} s_p`. -/
def linY {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) (s : Fin (dimP β - 1) → ℝ) :
    Fin T × Fin (dimP β) → ℝ := fun x => ∑ p, (V x.1 (succI p) x.2 : ℝ) * s p

theorem linY_update_grid {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) {G : ℕ}
    (c : Fin (dimP β - 1) → Fin G) (p : Fin (dimP β - 1)) (g : Fin G)
    (x : Fin T × Fin (dimP β)) :
    linY β V (gridPt G (Function.update c p g)) x =
      (linY β V (gridPt G c) x - (V x.1 (succI p) x.2 : ℝ) * (((c p : ℕ) : ℝ) / G)) +
        ((g : ℕ) : ℝ) / G * (V x.1 (succI p) x.2 : ℝ) := by
  classical
  unfold linY
  have e : ∀ p', gridPt G (Function.update c p g) p' =
      gridPt G c p' + if p' = p then ((g : ℕ) : ℝ) / G - ((c p : ℕ) : ℝ) / G else 0 := by
    intro p'
    by_cases h : p' = p
    · subst h; simp [gridPt]
    · simp [gridPt, Function.update_of_ne h, h]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- The relaxed boundary set: near a box boundary in some coordinate (twice the margin), or
chart remainder of some trial near a cut (with the Lipschitz allowance). -/
def e2Relax (D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) {T : ℕ}
    (Cs : Fin T → Finset ℝ) (ρ δ : ℝ) (Y : Fin T × Fin (dimP β) → ℝ) : Prop :=
  (∃ x : Fin T × Fin (dimP β), |dZ ((D : ℝ) * Y x - P x.2) - ε| < 2 * (D * ρ)) ∨
    ∃ i, ∃ q ∈ Cs i, |chartRem β D P J₀ t (fun k => Y (i, k)) - q| ≤
      δ + β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ))

/-- A point within `ρ` of the boundary set lies in the relaxed boundary set. -/
theorem e2Relax_of_near (hβ : 1 < β) {D : ℕ} (hD : 0 < D) {P : Fin (dimP β) → ℝ} {ε : ℝ}
    (hε : ε ≤ 1 / 8) (J₀ : ℕ) (t : ℝ) {T : ℕ} (Cs : Fin T → Finset ℝ) {ρ δ : ℝ}
    (hDρ : (D : ℝ) * ρ ≤ 1 / 8) {e Y : Fin T × Fin (dimP β) → ℝ}
    (he : e2Bad D P ε J₀ t Cs ρ δ e) (hnear : ∀ x, dZ (Y x - e x) < ρ) :
    e2Relax D P ε J₀ t Cs ρ δ Y := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rcases he with ⟨i, k, hik⟩ | ⟨i, hbox, q, hq, hrq⟩
  · refine Or.inl ⟨(i, k), ?_⟩
    have h1 := abs_dZ_sub_dZ_le ((D : ℝ) * Y (i, k) - P k) ((D : ℝ) * e (i, k) - P k)
    rw [show (D : ℝ) * Y (i, k) - P k - ((D : ℝ) * e (i, k) - P k) =
      (D : ℝ) * (Y (i, k) - e (i, k)) by ring] at h1
    have h2 := dZ_natMul_le D (Y (i, k) - e (i, k))
    have h4 := mul_lt_mul_of_pos_left (hnear (i, k)) hDr
    have h5 := abs_sub_le (dZ ((D : ℝ) * Y (i, k) - P k)) (dZ ((D : ℝ) * e (i, k) - P k)) ε
    simp only
    linarith
  · refine Or.inr ⟨i, q, hq, ?_⟩
    have hnear_i : ∀ k, dZ (Y (i, k) - e (i, k)) < ρ := fun k => hnear (i, k)
    have hbox' : boxTest D P (1 / 4) (fun k => Y (i, k)) := by
      intro k
      have h1 := abs_dZ_sub_dZ_le ((D : ℝ) * Y (i, k) - P k) ((D : ℝ) * e (i, k) - P k)
      rw [show (D : ℝ) * Y (i, k) - P k - ((D : ℝ) * e (i, k) - P k) =
        (D : ℝ) * (Y (i, k) - e (i, k)) by ring] at h1
      have h2 := dZ_natMul_le D (Y (i, k) - e (i, k))
      have h4 := mul_lt_mul_of_pos_left (hnear_i k) hDr
      have h6 := hbox k
      rw [abs_le] at h1
      simp only
      linarith
    have hsh := abs_chartRem_shift_le hβ (show (1 : ℝ) / 4 ≤ 1 / 4 from le_rfl)
      (by linarith) J₀ t (boxTest_mono (by linarith) hbox) hbox' hnear_i
    have := abs_sub_le (chartRem β D P J₀ t (fun k => Y (i, k)))
      (chartRem β D P J₀ t (fun k => e (i, k))) q
    linarith

open Classical in
/-- Annulus part: grid points whose coordinate `x` is near a box boundary. -/
theorem param_annulus_le {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) (ε : ℝ) {T : ℕ}
    (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ) (γ : Fin T × Fin (dimP β) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {G : ℕ} (hG : 0 < G) (x : Fin T × Fin (dimP β)) (p : Fin (dimP β - 1))
    (hp : V x.1 (succI p) x.2 ≠ 0) :
    (((univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      |dZ ((D : ℝ) * (linY β V (gridPt G c) x + γ x) - P x.2) - ε| < 2 * (D * ρ)).card : ℝ) ≤
      (G : ℝ) ^ (Fintype.card (Fin (dimP β - 1)) - 1) *
        (2 * ((D * (V x.1 (succI p) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * G + 1))) := by
  refine card_filter_le_fiber p _ (by positivity) fun c => ?_
  have e1 : ((univ : Finset (Fin G)).filter fun g : Fin G =>
      |dZ ((D : ℝ) * (linY β V (gridPt G (Function.update c p g)) x + γ x) - P x.2) - ε|
        < 2 * (D * ρ)) = (univ : Finset (Fin G)).filter fun g : Fin G =>
      |dZ ((D : ℝ) * ((linY β V (gridPt G c) x -
          (V x.1 (succI p) x.2 : ℝ) * (((c p : ℕ) : ℝ) / G) + γ x) +
        ((g : ℕ) : ℝ) / G * (V x.1 (succI p) x.2 : ℝ)) - P x.2) - ε| < 2 * (D * ρ) := by
    refine Finset.filter_congr fun g _ => ?_
    have : linY β V (gridPt G (Function.update c p g)) x + γ x =
        (linY β V (gridPt G c) x - (V x.1 (succI p) x.2 : ℝ) * (((c p : ℕ) : ℝ) / G) + γ x) +
          ((g : ℕ) : ℝ) / G * (V x.1 (succI p) x.2 : ℝ) := by
      rw [linY_update_grid]; ring
    rw [this]
  rw [e1]
  have := card_line_annulus_le hD (linY β V (gridPt G c) x -
    (V x.1 (succI p) x.2 : ℝ) * (((c p : ℕ) : ℝ) / G) + γ x) hp (P x.2) ε
    (by positivity : (0 : ℝ) < 2 * (D * ρ)) hG
  push_cast at this ⊢
  exact this

open Classical in
/-- Slab part: grid points whose chart remainder at the trial `i` is near the cut `q`. -/
theorem param_slab_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) (J₀ : ℕ)
    (t : ℝ) {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (γ : Fin T × Fin (dimP β) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {G : ℕ} (hG : 0 < G) (i : Fin T)
    (q : ℝ) (p : Fin (dimP β - 1)) (hp : phys β (fun k => (V i (succI p) k : ℝ)) ≠ 0) :
    (((univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      |chartRem β D P J₀ t (fun k => linY β V (gridPt G c) (i, k) + γ (i, k)) - q| ≤ δ).card
        : ℝ) ≤ (G : ℝ) ^ (Fintype.card (Fin (dimP β - 1)) - 1) *
        ((∏ k, (2 * D * (V i (succI p) k).natAbs + 3 : ℕ)) *
          (2 * (δ / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (V i (succI p) k : ℝ))| + 1)) := by
  refine card_filter_le_fiber p _ (by positivity) fun c => ?_
  have e1 : ((univ : Finset (Fin G)).filter fun g : Fin G =>
      |chartRem β D P J₀ t (fun k => linY β V (gridPt G (Function.update c p g)) (i, k)
        + γ (i, k)) - q| ≤ δ) = (univ : Finset (Fin G)).filter fun g : Fin G =>
      |chartRem β D P J₀ t (fun k => (linY β V (gridPt G c) (i, k) -
          (V i (succI p) k : ℝ) * (((c p : ℕ) : ℝ) / G) + γ (i, k)) +
        ((g : ℕ) : ℝ) / G * (V i (succI p) k : ℝ)) - q| ≤ δ := by
    refine Finset.filter_congr fun g _ => ?_
    have : (fun k => linY β V (gridPt G (Function.update c p g)) (i, k) + γ (i, k)) =
        fun k => (linY β V (gridPt G c) (i, k) -
          (V i (succI p) k : ℝ) * (((c p : ℕ) : ℝ) / G) + γ (i, k)) +
        ((g : ℕ) : ℝ) / G * (V i (succI p) k : ℝ) := by
      funext k
      rw [linY_update_grid]
      ring
    rw [this]
  rw [e1]
  exact card_line_slab_le hβ hD P J₀ t _ _ hp q hδ hG

open Classical in
/-- Paper, Appendix E, Lemma `d:low-boundary` (grid count on the parameter torus): the grid
points of `𝕋^{d−1}` whose joint trial point lies in the relaxed boundary set are at most
`G^{d−2}` times `∑_x bA x + ∑_i |Cs i| bB i`, where each box coordinate is counted on a
parameter line along which it moves (`prow`) and each cut slab of a trial on a parameter line
along which its chart remainder moves (`pcol`). -/
theorem param_grid_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) (ε : ℝ)
    (J₀ : ℕ) (t : ℝ) {T : ℕ} (Cs : Fin T → Finset ℝ) (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (γ : Fin T × Fin (dimP β) → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) {G : ℕ} (hG : 0 < G)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1))
    (hprow : ∀ x, V x.1 (succI (prow x)) x.2 ≠ 0)
    (pcol : Fin T → Fin (dimP β - 1))
    (hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0) :
    (((univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      e2Relax D P ε J₀ t Cs ρ δ (fun x => linY β V (gridPt G c) x + γ x)).card : ℝ) ≤
      (G : ℝ) ^ (Fintype.card (Fin (dimP β - 1)) - 1) *
        (∑ x : Fin T × Fin (dimP β),
            2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * G + 1)) +
          ∑ i, ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ)) *
            (2 * ((δ + β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ))) / β ^ J₀) * G /
              |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| + 1))) := by
  have hβ0 : 0 < β := by linarith
  set Lip : ℝ := β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) with hLip
  have hLip0 : 0 ≤ Lip := by positivity
  set GG : ℝ := (G : ℝ) ^ (Fintype.card (Fin (dimP β - 1)) - 1) with hGG
  set bA : Fin T × Fin (dimP β) → ℝ := fun x =>
    2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * G + 1)) with hbA
  set bB : Fin T → ℝ := fun i => (∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ)) *
    (2 * ((δ + Lip) / β ^ J₀) * G / |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| + 1)
    with hbB
  set A : Fin T × Fin (dimP β) → Finset (Fin (dimP β - 1) → Fin G) := fun x =>
    (univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      |dZ ((D : ℝ) * (linY β V (gridPt G c) x + γ x) - P x.2) - ε| < 2 * (D * ρ) with hA
  set B : (Σ _ : Fin T, ℝ) → Finset (Fin (dimP β - 1) → Fin G) := fun p =>
    (univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      |chartRem β D P J₀ t (fun k => linY β V (gridPt G c) (p.1, k) + γ (p.1, k)) - p.2| ≤
        δ + Lip with hB
  have hsub : ((univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      e2Relax D P ε J₀ t Cs ρ δ (fun x => linY β V (gridPt G c) x + γ x)) ⊆
      (univ.biUnion A) ∪ ((univ.sigma Cs).biUnion B) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rcases hc.2 with ⟨x, hx⟩ | ⟨i, q, hq, hiq⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨i, q⟩,
        Finset.mem_sigma.2 ⟨Finset.mem_univ _, hq⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiq⟩⟩)
  have hAx : ∀ x, ((A x).card : ℝ) ≤ GG * bA x := fun x =>
    param_annulus_le hD P ε V γ hρ hG x (prow x) (hprow x)
  have hBp : ∀ p : (Σ _ : Fin T, ℝ), ((B p).card : ℝ) ≤ GG * bB p.1 := fun p =>
    param_slab_le hβ hD P J₀ t V γ (by positivity) hG p.1 p.2 (pcol p.1) (hpcol p.1)
  have hcard : (((univ : Finset (Fin (dimP β - 1) → Fin G)).filter fun c =>
      e2Relax D P ε J₀ t Cs ρ δ (fun x => linY β V (gridPt G c) x + γ x)).card : ℝ) ≤
      ((univ.biUnion A).card : ℝ) + (((univ.sigma Cs).biUnion B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hA1 : ((univ.biUnion A).card : ℝ) ≤ ∑ x, GG * bA x := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    exact Finset.sum_le_sum fun x _ => hAx x
  have hB1 : (((univ.sigma Cs).biUnion B).card : ℝ) ≤ ∑ i, ((Cs i).card : ℝ) * (GG * bB i) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum fun q _ => hBp ⟨i, q⟩).trans (le_of_eq ?_)
    simp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have e1 : ∑ x, GG * bA x = GG * ∑ x, bA x := (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i, ((Cs i).card : ℝ) * (GG * bB i) = GG * ∑ i, ((Cs i).card : ℝ) * bB i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [mul_add, ← e1, ← e2]
  linarith

end

end GelfondSarnak.Pisot
