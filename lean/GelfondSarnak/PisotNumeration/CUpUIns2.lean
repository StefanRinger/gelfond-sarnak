import GelfondSarnak.PisotNumeration.CUpUIns

/-!
# The size of the insertion shifts in c:upper-tree

Paper: c:upper-tree, "Insertion". The shift of `x_o` is at most `n N^{1.77} Ŷ`, the shift of
`x_u` at most `n N^{1.001 ν_u} Ŷ`; with `X_o ≥ N^2/2` and `X_u ≥ N^{2ν_u}/2` every step costs at
most `4 n Ŷ N^{-m/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

theorem cupU_floor_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (max 1 ⌊x⌋₊ : ℕ) := by
  have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (max 1 ⌊x⌋₊ : ℕ) := by exact_mod_cast le_max_right _ _
  have h3 : (1 : ℝ) ≤ (max 1 ⌊x⌋₊ : ℕ) := by exact_mod_cast le_max_left _ _
  rcases le_or_gt x 2 with h | h
  · linarith
  · linarith

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

theorem inp_abs_le (hN : 1 ≤ D.N) (ι0 : D.IntV) (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh)
    (hy : ∀ e, |(y e : ℝ)| ≤ Yh) (i : Fin p.n) :
    |(D.inp ι0 y i : ℝ)| ≤ D.N ^ (2 * p.nuI (i.val + 1)) * Yh := by
  have h1 : (1 : ℝ) ≤ D.N ^ (2 * p.nuI (i.val + 1)) :=
    Real.one_le_rpow hN (by have := p.nuI_pos (i.val + 1); linarith)
  unfold inp
  split_ifs with hi
  · obtain ⟨a1, a2⟩ := D.xv_le hN ι0 (i.val + 1) (by omega) (by omega)
    rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
    nlinarith
  · have := hy ⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩
    nlinarith

theorem shift_le (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) (ι0 : D.IntV)
    (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hy : ∀ e, |(y e : ℝ)| ≤ Yh) (c : Fin (p.P + 1)) :
    |(D.shiftAt τL y ι0 c.val : ℝ)| ≤ p.n * (D.N ^ (if c.val = 0 then (177 / 100 : ℝ)
      else 1001 / 1000 * p.nuI c.val) * Yh) := by
  have hN0 : 0 < D.N := by linarith
  have hk := kappa_le_one p.fixed
  have hk0 := (kappa_pos p.fixed).le
  unfold shiftAt
  have hgen : ∀ (f : Fin p.n → ℤ) (B : ℝ), (∀ i, |(f i : ℝ)| ≤ B) →
      |((∑ i : Fin p.n, f i : ℤ) : ℝ)| ≤ p.n * B := by
    intro f B hf
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin p.n, B := Finset.sum_le_sum (fun i _ => hf i)
      _ = _ := by simp
  split_ifs with hc0
  · unfold hc
    apply hgen
    intro i
    split_ifs with hi
    · push_cast
      rw [abs_mul]
      obtain ⟨d1, d2⟩ := D.Dn_bound τL hN hR hroot hR₀ hR₀N ι0 i
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
      have hinp := D.inp_abs_le hN ι0 y hY1 hy i
      calc (D.Dn τL ι0 i : ℝ) * |(D.inp ι0 y i : ℝ)| ≤
            D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - 2 * p.nuI (i.val + 1)) *
              (D.N ^ (2 * p.nuI (i.val + 1)) * Yh) :=
            mul_le_mul d2 hinp (abs_nonneg _) (by positivity)
        _ = D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000) * Yh := by
            rw [← mul_assoc, ← Real.rpow_add hN0]; ring_nf
        _ ≤ D.N ^ (177 / 100 : ℝ) * Yh := by
            gcongr
            linarith
    · simp; positivity
  · unfold hr
    apply hgen
    intro i
    split_ifs with hi
    · push_cast
      rw [abs_mul]
      have hm := D.mult_bound τL hR hroot ι0 i (by omega)
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
      have hinp := D.inp_abs_le hN ι0 y hY1 hy i
      have hch := p.nuI_child i
      rw [hi] at hm hch
      have hν := (p.nuI_pos c.val).le
      calc (D.mult τL ι0 i : ℝ) * |(D.inp ι0 y i : ℝ)| ≤
            D.N ^ p.nuI c.val * (D.N ^ (2 * p.nuI (i.val + 1)) * Yh) :=
            mul_le_mul hm.2 hinp (abs_nonneg _) (by positivity)
        _ = D.N ^ (p.nuI c.val + 2 * p.nuI (i.val + 1)) * Yh := by
            rw [← mul_assoc, ← Real.rpow_add hN0]
        _ ≤ D.N ^ (1001 / 1000 * p.nuI c.val) * Yh := by
            have : p.fixed.kappa * p.nuI c.val ≤ p.nuI c.val := by nlinarith
            gcongr
            linarith
    · simp; positivity

/-- Paper: c:upper-tree. The insertion estimate for fixed leaf values. -/
theorem insertion (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ))
    (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hy : ∀ e, |(y e : ℝ)| ≤ Yh)
    (J : ℤ → ℂ) (hJ : ∀ z, ‖J z‖ ≤ 1) :
    ‖D.intLaw.complex (fun ι0 => J (D.Xp τL ι0 y)) - cupMean (D.Xr 0) J‖ ≤
      (p.P + 1) * (4 * p.n * Yh * D.N ^ (-(minimumGamma p.fixed / 2))) := by
  have hN0 : 0 < D.N := by linarith
  have hch := D.chain τL y J hJ (fun c => p.n * (D.N ^ (if c = 0 then (177 / 100 : ℝ)
      else 1001 / 1000 * p.nuI c) * Yh))
    (fun c ι0 => D.shift_le τL hN hR hroot hR₀ hR₀N ι0 y hY1 hy c) (p.P + 1) le_rfl
  simp_rw [Gc_top] at hch
  rw [chain_base] at hch
  refine hch.trans ?_
  have hm0 := minimumGamma_pos p.fixed
  have hterm : ∀ c ∈ Finset.range (p.P + 1), 2 * (p.n * (D.N ^ (if c = 0 then (177 / 100 : ℝ)
      else 1001 / 1000 * p.nuI c) * Yh)) / D.Xn c ≤
      4 * p.n * Yh * D.N ^ (-(minimumGamma p.fixed / 2)) := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hXn : D.Xn c = (D.Xr ⟨c, hc⟩ : ℝ) := by unfold Xn; rw [dif_pos hc]
    rw [hXn]
    have hXpos : (0 : ℝ) < D.Xr ⟨c, hc⟩ := by exact_mod_cast D.Xr_pos _
    rw [div_le_iff₀ hXpos]
    split_ifs with hc0
    · -- the root variable
      have hX : D.N ^ (2 : ℝ) / 2 ≤ (D.Xr ⟨c, hc⟩ : ℝ) := by
        unfold Xr
        rw [if_pos hc0]
        have := cupU_floor_half (x := D.N ^ 2) (by nlinarith)
        rw [Real.rpow_two]
        exact_mod_cast this
      have hmr : minimumGamma p.fixed ≤ 1 / 1000 := by
        have h1 := minimumGamma_le_root p.fixed
        have h2 := p.gamI_le_nuI (c := 0) (by omega)
        rw [p.gamI_zero, p.nuI_zero] at h2
        have := kappa_le_one p.fixed
        linarith
      have he : D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (2 : ℝ) ≥ D.N ^ (177 / 100 : ℝ) := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      have hY0 : 0 ≤ (p.n : ℝ) * Yh := by positivity
      have hpos : 0 ≤ D.N ^ (-(minimumGamma p.fixed / 2)) := by positivity
      have k1 := mul_le_mul_of_nonneg_left hX (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (p.n * Yh)) hpos)
      have k2 := mul_le_mul_of_nonneg_left he.le (by positivity : (0 : ℝ) ≤ 2 * (p.n * Yh))
      calc 2 * (p.n * (D.N ^ (177 / 100 : ℝ) * Yh)) = 2 * (p.n * Yh) * D.N ^ (177 / 100 : ℝ) := by
            ring
        _ ≤ 2 * (p.n * Yh) * (D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (2 : ℝ)) := k2
        _ = 4 * (p.n * Yh) * D.N ^ (-(minimumGamma p.fixed / 2)) * (D.N ^ (2 : ℝ) / 2) := by ring
        _ ≤ 4 * (p.n * Yh) * D.N ^ (-(minimumGamma p.fixed / 2)) * (D.Xr ⟨c, hc⟩ : ℝ) := k1
        _ = _ := by ring
    · -- an internal variable
      have hcP : c - 1 < p.P := by omega
      have hν := p.nuI_pos c
      have hx1 : (1 : ℝ) ≤ D.N ^ (2 * p.nuI c) := Real.one_le_rpow hN (by linarith)
      have hX : D.N ^ (2 * p.nuI c) / 2 ≤ (D.Xr ⟨c, hc⟩ : ℝ) := by
        unfold Xr
        rw [if_neg hc0]
        exact cupU_floor_half hx1
      have hmν : minimumGamma p.fixed ≤ p.nuI c := by
        have h1 := p.minimumGamma_le_gamI (c := c) (by omega)
        have h2 := p.gamI_le_nuI (c := c) (by omega)
        have := kappa_le_one p.fixed
        have : p.fixed.kappa * p.nuI c ≤ p.nuI c := by nlinarith
        linarith
      have he : D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (2 * p.nuI c) ≥
          D.N ^ (1001 / 1000 * p.nuI c) := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      have hY0 : 0 ≤ (p.n : ℝ) * Yh := by positivity
      have hpos : 0 ≤ D.N ^ (-(minimumGamma p.fixed / 2)) := by positivity
      have k1 := mul_le_mul_of_nonneg_left hX (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (p.n * Yh)) hpos)
      have k2 := mul_le_mul_of_nonneg_left he.le (by positivity : (0 : ℝ) ≤ 2 * (p.n * Yh))
      calc 2 * (p.n * (D.N ^ (1001 / 1000 * p.nuI c) * Yh)) =
            2 * (p.n * Yh) * D.N ^ (1001 / 1000 * p.nuI c) := by ring
        _ ≤ 2 * (p.n * Yh) * (D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (2 * p.nuI c)) := k2
        _ = 4 * (p.n * Yh) * D.N ^ (-(minimumGamma p.fixed / 2)) * (D.N ^ (2 * p.nuI c) / 2) := by
            ring
        _ ≤ 4 * (p.n * Yh) * D.N ^ (-(minimumGamma p.fixed / 2)) * (D.Xr ⟨c, hc⟩ : ℝ) := k1
        _ = _ := by ring
  calc _ ≤ ∑ _c ∈ Finset.range (p.P + 1), 4 * p.n * Yh * D.N ^ (-(minimumGamma p.fixed / 2)) :=
        Finset.sum_le_sum hterm
    _ = _ := by simp

end CUpUDat

end GelfondSarnak.PisotNumeration
