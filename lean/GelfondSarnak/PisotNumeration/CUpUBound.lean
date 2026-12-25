import GelfondSarnak.PisotNumeration.CUpULeafChar

/-!
# Scale comparisons, multipliers, steps and subtree values in c:upper-tree

Paper: c:upper-tree, "Scales". The scale `ν_u` of a processed node is at most
`γ_{par u}/(1000 s^2)`, its contraction `γ_u` at most `γ_{par u}/10^6`, and every later
processed scale at most `γ_u/(1000 s^2)`. Multipliers of children of `u` are at most `N^{ν_u}`,
every step is at most `N^{1.76 + 2κ/10^6}`, and subtree values satisfy the budget bound
`|X_w| ≤ (n+2)^{n-w} N^{3ν_w} Ŷ` (internal) resp. `Ŷ` (leaves).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUPar

variable (p : CUpUPar)

theorem nu_rec_le (u : Fin p.P) :
    p.nuI (u.val + 1) ≤ p.gamI (p.par (p.recNode u)) / (1000 * (p.s : ℝ) ^ 2) := by
  rw [p.nuI_rec, ← p.parentGamma_eq, ← p.recd_node]
  exact div_le_div_of_nonneg_right (parameterTree_processed_parent p.fixed (p.recd_mem u))
    (by positivity)

theorem gam_rec_le (u : Fin p.P) :
    p.gamI (u.val + 1) ≤ p.gamI (p.par (p.recNode u)) / 1000000 := by
  rw [p.gamI_rec, ← p.parentGamma_eq, ← p.recd_node]
  exact (ProcessingRecord.gamma_le_previous p.fixed _).trans
    (div_le_div_of_nonneg_right (parameterTree_processed_parent p.fixed (p.recd_mem u))
      (by norm_num))

theorem nu_later_le (u j : Fin p.P) (h : u.val < j.val) :
    p.nuI (j.val + 1) ≤ p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2) := by
  rw [p.nuI_rec, p.gamI_rec]
  exact parameterTree_later_scale p.fixed (p.recd_mem u) (p.recd_mem j)
    (by rw [p.recd_creation, p.recd_creation]; omega)

theorem gamI_pos' (c : ℕ) (hc : c ≤ p.P) : 0 < p.gamI c :=
  lt_of_lt_of_le (minimumGamma_pos p.fixed) (p.minimumGamma_le_gamI hc)

theorem nu_child_half (i : Fin p.n) : 2 * p.nuI (i.val + 1) ≤ p.nuI (p.par i) := by
  have h1 := p.nuI_child i
  have h2 := kappa_le_one p.fixed
  have h3 := (p.nuI_pos (p.par i)).le
  have h4 := (kappa_pos p.fixed).le
  nlinarith

theorem nu_le_small (i : Fin p.n) : p.nuI (i.val + 1) ≤ 1 / 1000000 := by
  have h1 := p.nuI_child i
  have h2 := kappa_le_one p.fixed
  have h3 := p.nuI_le_one (p.par i) (by have := p.par_le i; have := i.isLt; omega)
  have h4 := (kappa_pos p.fixed).le
  have h5 := (p.nuI_pos (p.par i)).le
  calc p.nuI (i.val + 1) ≤ p.fixed.kappa * p.nuI (p.par i) / 1000000 := h1
    _ ≤ 1 * 1 / 1000000 := by gcongr
    _ = 1 / 1000000 := by norm_num

end CUpUPar

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- Paper: c:adaptive-return. The multiplier of a child of `u` is at most `N^{ν_u}`. -/
theorem mult_bound (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests) (ι0 : D.IntV)
    (j : Fin p.n) (hp : p.par j ≠ 0) :
    1 ≤ D.mult τL ι0 j ∧ (D.mult τL ι0 j : ℝ) ≤ D.N ^ p.nuI (p.par j) := by
  obtain ⟨u, hu, -⟩ := p.parent_record j hp
  have hu' : p.par j = u.val + 1 := hu.symm
  rw [D.mult_child τL ι0 j u hu']
  have hA := D.Dn_inherited τL hR hroot ι0 (p.recNode u)
  rw [tau_recNode τL u] at hA
  have hspec := D.lnon_spec τL hR j u hu' _ (D.zpt (D.stepN τL ι0) ι0 u)
    (D.stepsAt (D.stepN τL ι0) u) hA
  refine ⟨by exact_mod_cast hspec.1, ?_⟩
  rw [hu']
  exact_mod_cast hspec.2.1

/-- Paper: c:upper-tree. Every step is positive and at most `N^{1.76} N^{2κ/10^6 - 2ν_i}`. -/
theorem Dn_bound (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) (ι0 : D.IntV) :
    ∀ i : Fin p.n, 1 ≤ D.Dn τL ι0 i ∧ (D.Dn τL ι0 i : ℝ) ≤
      D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - 2 * p.nuI (i.val + 1)) := by
  have hN0 : 0 < D.N := by linarith
  have key : ∀ k : ℕ, ∀ i : Fin p.n, i.val = k → 1 ≤ D.Dn τL ι0 i ∧ (D.Dn τL ι0 i : ℝ) ≤
      D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - 2 * p.nuI (i.val + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      by_cases hp : p.par i = 0
      · rw [D.Dn_root τL ι0 i hp]
        have hs := D.lroot_spec τL hR hroot i hp
        refine ⟨?_, ?_⟩
        · have : (1 : ℤ) ≤ D.lroot τL i := by exact_mod_cast hs.1
          have : (1 : ℤ) ≤ D.R₀ := by exact_mod_cast hR₀
          nlinarith
        · have hc := p.nuI_child i
          rw [hp, p.nuI_zero] at hc
          push_cast
          calc (D.R₀ : ℝ) * (D.lroot τL i : ℝ) ≤ D.N ^ (76 / 100 : ℝ) * D.N := by
                gcongr
                exact hs.2.1
            _ = D.N ^ ((176 / 100 : ℝ)) := by
                rw [show (176 / 100 : ℝ) = 76 / 100 + 1 by norm_num, Real.rpow_add hN0,
                  Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      · obtain ⟨u, hu, -⟩ := p.parent_record i hp
        have hu' : p.par i = u.val + 1 := hu.symm
        have hlt : u.val < k := by have := p.par_le i; omega
        obtain ⟨h1, h2⟩ := ih u.val hlt (p.recNode u) rfl
        have hm := D.mult_bound τL hR hroot ι0 i hp
        have hDm := D.Dn_mult τL ι0 (p.recNode u) i (by simp [CUpUPar.recNode]; omega)
        rw [hDm]
        refine ⟨by nlinarith [hm.1], ?_⟩
        push_cast
        have hrn : (p.recNode u).val = u.val := rfl
        rw [hrn] at h2
        rw [hu'] at hm
        have hhalf := p.nu_child_half i
        rw [hu'] at hhalf
        calc (D.Dn τL ι0 (p.recNode u) : ℝ) * (D.mult τL ι0 i : ℝ) ≤
              D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - 2 * p.nuI (u.val + 1)) *
                D.N ^ p.nuI (u.val + 1) := by
              gcongr
              · exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
              · exact hm.2
          _ = D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - p.nuI (u.val + 1)) := by
              rw [← Real.rpow_add hN0]; ring_nf
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  exact fun i => key i.val i rfl

/-- The budget of subtree values: `(n+2)^{n-w} N^{3ν_w} Ŷ` at internal nodes, `Ŷ` at leaves. -/
def bndT (Yh : ℝ) (i : Fin p.n) : ℝ :=
  if i.val < p.P then ((p.n : ℝ) + 2) ^ (p.n - i.val) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh
  else Yh

theorem xv_le (hN : 1 ≤ D.N) (ι0 : D.IntV) (c : ℕ) (hc : c ≠ 0) (hcP : c < p.P + 1) :
    1 ≤ D.xv ι0 c ∧ (D.xv ι0 c : ℝ) ≤ D.N ^ (2 * p.nuI c) := by
  unfold xv
  rw [dif_pos hcP]
  have h1 := (ι0 ⟨c, hcP⟩).isLt
  refine ⟨by omega, ?_⟩
  have h2 : ((ι0 ⟨c, hcP⟩).val : ℝ) + 1 ≤ (D.Xr ⟨c, hcP⟩ : ℝ) := by exact_mod_cast h1
  have h3 : (D.Xr ⟨c, hcP⟩ : ℝ) ≤ D.N ^ (2 * p.nuI c) := by
    unfold Xr
    rw [if_neg hc]
    have h4 : (1 : ℝ) ≤ D.N ^ (2 * p.nuI c) :=
      Real.one_le_rpow hN (by have := p.nuI_pos c; linarith)
    rcases le_total 1 ⌊D.N ^ (2 * p.nuI c)⌋₊ with h | h
    · rw [max_eq_right h]; exact Nat.floor_le (by linarith)
    · rw [max_eq_left h]; push_cast; exact h4
  push_cast
  linarith

/-- Paper: c:upper-tree. The budget inequality of subtree values. -/
theorem budget_ineq (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (ι0 : D.IntV) (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hYh : ∀ e, |(y e : ℝ)| ≤ Yh)
    (i : Fin p.n) : |(D.inp ι0 y i : ℝ)| + (∑ j : Fin p.n,
      if p.par j = i.val + 1 then |(D.mult τL ι0 j : ℝ)| * D.bndT Yh j else 0) ≤ D.bndT Yh i := by
  have hN0 : 0 < D.N := by linarith
  by_cases hi : i.val < p.P
  · -- internal node: input and children
    have hν := p.nuI_pos (i.val + 1)
    have hinp : |(D.inp ι0 y i : ℝ)| ≤ D.N ^ (3 * p.nuI (i.val + 1)) := by
      unfold inp
      rw [dif_pos hi]
      obtain ⟨h1, h2⟩ := D.xv_le hN ι0 (i.val + 1) (by omega) (by omega)
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
    have hchild : ∀ j : Fin p.n, (if p.par j = i.val + 1 then
        |(D.mult τL ι0 j : ℝ)| * D.bndT Yh j else 0) ≤
        if p.par j = i.val + 1 then
          ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh else 0 := by
      intro j
      split_ifs with hj
      · have hm := D.mult_bound τL hR hroot ι0 j (by omega)
        rw [hj] at hm
        have hji : i.val < j.val := by have := p.par_le j; omega
        rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
        have hhalf := p.nu_child_half j
        rw [hj] at hhalf
        have hνj := p.nuI_pos (j.val + 1)
        unfold bndT
        split_ifs with hjP
        · calc (D.mult τL ι0 j : ℝ) * (((p.n : ℝ) + 2) ^ (p.n - j.val) *
                D.N ^ (3 * p.nuI (j.val + 1)) * Yh) ≤ D.N ^ p.nuI (i.val + 1) *
                (((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (j.val + 1)) * Yh) := by
                have e2 : ((p.n : ℝ) + 2) ^ (p.n - j.val) ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) :=
                  pow_le_pow_right₀ (by linarith) (by omega)
                have hB : 0 ≤ D.N ^ (3 * p.nuI (j.val + 1)) := by positivity
                exact mul_le_mul hm.2 (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right e2 hB) (by linarith)) (by positivity) (by positivity)
            _ = ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) *
                (D.N ^ p.nuI (i.val + 1) * D.N ^ (3 * p.nuI (j.val + 1))) * Yh := by ring
            _ ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
                rw [← Real.rpow_add hN0]
                gcongr
                linarith
        · calc (D.mult τL ι0 j : ℝ) * Yh ≤ D.N ^ p.nuI (i.val + 1) * Yh := by
                gcongr; exact hm.2
            _ ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
                have h1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) :=
                  one_le_pow₀ (by linarith)
                have h2 : D.N ^ p.nuI (i.val + 1) ≤ D.N ^ (3 * p.nuI (i.val + 1)) :=
                  Real.rpow_le_rpow_of_exponent_le hN (by linarith)
                have h3 : 0 ≤ D.N ^ p.nuI (i.val + 1) := by positivity
                have h4 : D.N ^ p.nuI (i.val + 1) ≤
                    ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) := by
                  nlinarith
                exact mul_le_mul_of_nonneg_right h4 (by linarith)
      · exact le_rfl
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hchild j)
    have hcount : (∑ j : Fin p.n, if p.par j = i.val + 1 then
        ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh else 0) ≤
        (p.n : ℝ) * (((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh) := by
      have hb : 0 ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
        positivity
      calc _ ≤ ∑ _j : Fin p.n,
            ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh :=
            Finset.sum_le_sum (fun j _ => by split_ifs <;> linarith)
        _ = _ := by simp
    have hbi : D.bndT Yh i =
        ((p.n : ℝ) + 2) ^ (p.n - i.val) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
      unfold bndT; rw [if_pos hi]
    rw [hbi]
    have hpow : ((p.n : ℝ) + 2) ^ (p.n - i.val) =
        ((p.n : ℝ) + 2) * ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) := by
      rw [← pow_succ']; congr 1; have := i.isLt; omega
    rw [hpow]
    have hA : 0 ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) := by positivity
    have hB : 0 ≤ D.N ^ (3 * p.nuI (i.val + 1)) := by positivity
    have h1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) := one_le_pow₀ (by linarith)
    have hX : D.N ^ (3 * p.nuI (i.val + 1)) ≤
        ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
      have := mul_le_mul h1 hY1 (by norm_num) hA
      nlinarith
    have : (p.n : ℝ) * (((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh) +
        ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh ≤
        ((p.n : ℝ) + 2) * ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) *
          D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
      have : 0 ≤ ((p.n : ℝ) + 2) ^ (p.n - i.val - 1) * D.N ^ (3 * p.nuI (i.val + 1)) * Yh := by
        positivity
      nlinarith
    linarith
  · -- leaf: no children
    have hnone : ∀ j : Fin p.n, p.par j ≠ i.val + 1 := by
      intro j hj; have := p.par_le_P j; omega
    simp only [hnone, if_false, Finset.sum_const_zero, add_zero]
    unfold bndT inp
    rw [if_neg hi, dif_neg hi]
    exact hYh _

/-- Paper: c:upper-tree. The budget bound for subtree values. -/
theorem Tv_bound (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (ι0 : D.IntV) (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hYh : ∀ e, |(y e : ℝ)| ≤ Yh) :
    ∀ i, |(D.Tv τL ι0 y i : ℝ)| ≤ D.bndT Yh i :=
  Local.subtreeValue_abs_le _ p.par_le _ _ _ (D.budget_ineq τL hN hR hroot ι0 y hY1 hYh)

end CUpUDat

end GelfondSarnak.PisotNumeration
