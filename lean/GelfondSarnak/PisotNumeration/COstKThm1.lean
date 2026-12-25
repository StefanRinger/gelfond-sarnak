import GelfondSarnak.PisotNumeration.COstKMain

/-!
# Marked Ostrowski cube: the cube of order two

Paper, Appendix `pisot.tex`, Lemma `c:ostrowski-cube` for the cube of order two and offsets
indexed by an arbitrary finite type with a reference offset `c_{i₀} = 0`: there are a good set
`G` and a bound `bnd` with `𝒜(c) ≤ bnd` on `G`, such that for every offset law `ν` (total mass
`≤ M`, arc bounds with constant `C_arc` for the external offsets)
`bnd · |ν| + ν(Gᶜ) ≤ C Q^{-κ ‖d_α θ_{i₀}‖²}`.

* `costk_one`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma costk_distZ_le_half (t : ℝ) : distZ t ≤ 1 / 2 := abs_sub_round t

lemma costk_arc_mono {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → ℝ} {C C' Q : ℝ}
    (hQ : 0 ≤ Q) (hCC : C ≤ C') (h : CostkArc ν X C Q) : CostkArc ν X C' Q := fun b ℓ h0 h1 =>
  (h b ℓ h0 h1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC
    (add_nonneg h0 (Real.rpow_nonneg hQ _))))

lemma costk_arith_good {x β ρ δ K' c₁ C₁ h n m : ℝ} (hβ : 0 ≤ β) (hx : β * ρ ^ 2 ≤ x)
    (hm : n / 2 ≤ m) (hn : 0 ≤ n) (hc : c₁ * h - C₁ ≤ n) (hβδ : δ ^ 2 / K' ^ 2 ≤ β)
    (hδ : δ ^ 2 ≤ 1 / 4) (hK : 0 < K') (hC : 0 ≤ C₁) :
    -(x * m) ≤ -(ρ ^ 2 * c₁ / (2 * K' ^ 2) * δ ^ 2 * h) + ρ ^ 2 * C₁ / (8 * K' ^ 2) := by
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hδK : 0 ≤ δ ^ 2 / K' ^ 2 := by positivity
  have hm0 : 0 ≤ m := by linarith
  have e1 : β * ρ ^ 2 * m ≤ x * m := mul_le_mul_of_nonneg_right hx hm0
  have e2 : β * ρ ^ 2 * (n / 2) ≤ β * ρ ^ 2 * m :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hβ hρ2)
  have e3 : δ ^ 2 / K' ^ 2 * ρ ^ 2 * (n / 2) ≤ β * ρ ^ 2 * (n / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβδ hρ2) (by linarith)
  have e4 : δ ^ 2 / K' ^ 2 * ρ ^ 2 * ((c₁ * h - C₁) / 2) ≤ δ ^ 2 / K' ^ 2 * ρ ^ 2 * (n / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδK hρ2)
  have e5 : δ ^ 2 / K' ^ 2 * ρ ^ 2 * ((c₁ * h - C₁) / 2) =
      ρ ^ 2 * c₁ / (2 * K' ^ 2) * δ ^ 2 * h - δ ^ 2 * (ρ ^ 2 * C₁ / (2 * K' ^ 2)) := by
    field_simp
  have e6 : δ ^ 2 * (ρ ^ 2 * C₁ / (2 * K' ^ 2)) ≤ 1 / 4 * (ρ ^ 2 * C₁ / (2 * K' ^ 2)) :=
    mul_le_mul_of_nonneg_right hδ (by positivity)
  have e7 : 1 / 4 * (ρ ^ 2 * C₁ / (2 * K' ^ 2)) = ρ ^ 2 * C₁ / (8 * K' ^ 2) := by
    field_simp; ring
  linarith

lemma costk_arith_dev {n h δ c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hδ : δ ^ 2 ≤ 1 / 4) (hh : 0 ≤ h)
    (hc : c₁ * h - C₁ ≤ n) :
    -(n * Real.log 2) ≤ -(4 * c₁ * Real.log 2 * δ ^ 2 * h) + C₁ * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : 4 * c₁ * Real.log 2 * δ ^ 2 * h ≤ c₁ * Real.log 2 * h := by
    have h4 : 4 * δ ^ 2 ≤ 1 := by linarith
    have h0 : 0 ≤ c₁ * Real.log 2 * h := by positivity
    calc 4 * c₁ * Real.log 2 * δ ^ 2 * h = (4 * δ ^ 2) * (c₁ * Real.log 2 * h) := by ring
      _ ≤ 1 * (c₁ * Real.log 2 * h) := mul_le_mul_of_nonneg_right h4 h0
      _ = c₁ * Real.log 2 * h := one_mul _
  have e2 : (c₁ * h - C₁) * Real.log 2 ≤ n * Real.log 2 := mul_le_mul_of_nonneg_right hc hl2.le
  have e3 : (c₁ * h - C₁) * Real.log 2 = c₁ * Real.log 2 * h - C₁ * Real.log 2 := by ring
  linarith

lemma costk_arith_pow {y : ℝ} {n L R : ℕ} (hy0 : 0 ≤ y) (hy : y ≤ (1 / 2) ^ (4 * (R + 1)))
    (hnL : 2 * n ≤ 4 * (R + 1) * L) : (2 : ℝ) ^ n * y ^ L ≤ Real.exp (-(n * Real.log 2)) := by
  have h1 : y ^ L ≤ ((1 / 2 : ℝ) ^ (4 * (R + 1))) ^ L := pow_le_pow_left₀ hy0 hy L
  have h2 : ((1 / 2 : ℝ) ^ (4 * (R + 1))) ^ L ≤ (1 / 2) ^ (2 * n) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnL
  have h3 : (2 : ℝ) ^ n * (1 / 2) ^ (2 * n) = Real.exp (-(n * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), two_mul, pow_add,
      one_div_pow]
    field_simp
  calc (2 : ℝ) ^ n * y ^ L ≤ 2 ^ n * (1 / 2) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := h3

lemma costk_arith_q {Q κ δ : ℝ} {qv : ℝ} (hQ : 1 ≤ Q) (hq : qv ≤ Q) (hκ8 : κ ≤ 8) (hδ : δ ^ 2 ≤ 1 / 4) :
    qv * Q ^ (-3 : ℝ) ≤ Q ^ (-(κ * δ ^ 2)) := by
  have hQ0 : 0 < Q := by linarith
  have hk : κ * δ ^ 2 ≤ 8 * (1 / 4) :=
    mul_le_mul hκ8 hδ (sq_nonneg δ) (by norm_num)
  calc qv * Q ^ (-3 : ℝ) ≤ Q * Q ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hQ0.le _)
    _ = Q ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = 1 + -3 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
    _ ≤ Q ^ (-(κ * δ ^ 2)) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

open Classical in
/-- Paper: c:ostrowski-cube, cube of order two (offsets indexed by a finite type). -/
theorem costk_one (hb : Bounded a A) (hd : DensityCondition a A) (R : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M Carc : ℝ, ∃ C : ℝ, ∀ Q : ℝ, 1 ≤ Q →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ R + 1 →
      ∀ (i₀ : ι) (θ : ι → ℝ), ∃ (G : Set (ι → ℝ)) (bnd : ℝ), MeasurableSet G ∧ 0 ≤ bnd ∧
        (∀ c ∈ G, costkA1 a (costcFirst a Q) θ c ≤ bnd) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω), ν Set.univ ≤ ENNReal.ofReal M →
          ∀ Φ : Ω → ι → ℝ, (∀ᵐ ω ∂ν, Φ ω i₀ = 0) →
          (∀ i, i ≠ i₀ → CostkArc ν (fun ω => Φ ω i) Carc Q) →
          bnd * (ν Set.univ).toReal + (ν (Φ ⁻¹' Gᶜ)).toReal ≤
            C * Q ^ (-(κ * distZ ((dAlpha a A : ℝ) * θ i₀) ^ 2)) := by
  have hA1 : 1 ≤ A := (hb.pos 1 le_rfl).trans (hb.le 1 le_rfl)
  obtain ⟨ℋ, hℋd⟩ : ∃ ℋ : Finset ℕ,
      ℋ = (Finset.Icc 1 A).filter fun x => PosLowerDensity {i | a i = x} := ⟨_, rfl⟩
  have hℋ : ℋ.gcd id = dAlpha a A := by rw [hℋd]; exact hd
  obtain ⟨c₀, hc₀, N₀, hden⟩ := costk_density_unif (a := a) ℋ fun x hx => by
    rw [hℋd] at hx; exact (mem_filter.mp hx).2
  obtain ⟨Kb, hKb, hbez⟩ := costk_distZ_gcd ℋ
  obtain ⟨e, he⟩ : ∃ e, e = 4 * R + A + 14 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 2 * e + 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * U + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * U := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * B + 1 := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = B + 2 := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℝ, K' = Kb + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = costkRho A B := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁d⟩ : ∃ c₁ : ℝ, c₁ = c₀ / g := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁d⟩ : ∃ C₁ : ℝ, C₁ = (c₀ * Kc + c₀ * N₀ + Kc + 1) / g + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = Real.log ((A : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁d⟩ : ∃ κ₁ : ℝ, κ₁ = ρ ^ 2 * c₁ / (2 * K' ^ 2) := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂d⟩ : ∃ κ₂ : ℝ, κ₂ = 4 * c₁ * Real.log 2 := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by rw [hg]; positivity
  have hK' : 0 < K' := by rw [hK'd]; linarith
  have hρ : 0 < ρ := by rw [hρd]; exact costk_rho_pos A B
  have hc₁ : 0 < c₁ := by rw [hc₁d]; exact div_pos hc₀ hg0
  have hC₁ : 0 ≤ C₁ := by rw [hC₁d]; positivity
  have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hΛ : 0 < Λ := by rw [hΛd]; exact Real.log_pos (by linarith)
  have hκ₁ : 0 < κ₁ := by rw [hκ₁d]; positivity
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hκ₂ : 0 < κ₂ := by rw [hκ₂d]; positivity
  have hκpos : 0 < min (min κ₁ κ₂ / Λ) 8 := lt_min (div_pos (lt_min hκ₁ hκ₂) hΛ) (by norm_num)
  refine ⟨min (min κ₁ κ₂ / Λ) 8, hκpos, fun M Carc => ?_⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = min (min κ₁ κ₂ / Λ) 8 := ⟨_, rfl⟩
  rw [← hκd]
  have hκ0 : 0 ≤ κ := by rw [hκd]; exact hκpos.le
  have hκle : κ ≤ min κ₁ κ₂ / Λ := by rw [hκd]; exact min_le_left _ _
  have hκ8 : κ ≤ 8 := by rw [hκd]; exact min_le_right _ _
  have hκΛ : κ * Λ ≤ min κ₁ κ₂ := by
    have := mul_le_mul_of_nonneg_right hκle hΛ.le
    rwa [div_mul_cancel₀ _ hΛ.ne'] at this
  have hκΛ1 : κ * Λ ≤ κ₁ := hκΛ.trans (min_le_left _ _)
  have hκΛ2 : κ * Λ ≤ κ₂ := hκΛ.trans (min_le_right _ _)
  obtain ⟨M', hM'd⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  obtain ⟨C', hC'd⟩ : ∃ C' : ℝ, C' = max Carc 0 := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁d⟩ : ∃ E₁ : ℝ, E₁ = Real.exp (ρ ^ 2 * C₁ / (8 * K' ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂d⟩ : ∃ E₂ : ℝ, E₂ = Real.exp (C₁ * Real.log 2) := ⟨_, rfl⟩
  have hE₁ : 0 ≤ E₁ := by rw [hE₁d]; positivity
  have hE₂ : 0 ≤ E₂ := by rw [hE₂d]; positivity
  have hM' : 0 ≤ M' := by rw [hM'd]; exact le_max_right _ _
  have hC' : 0 ≤ C' := by rw [hC'd]; exact le_max_right _ _
  have hCnn : 0 ≤ M' * E₁ + R * C' * (E₂ + 1) :=
    add_nonneg (mul_nonneg hM' hE₁) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC')
      (by linarith))
  refine ⟨M' * E₁ + R * C' * (E₂ + 1) + M', fun Q hQ ι _ _ hcard i₀ θ => ?_⟩
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hQh, hqh1, hlog⟩ := costk_first_spec hb hQ
  rw [← hΛd] at hlog
  generalize costcFirst a Q = h at hQh hqh1 hlog ⊢
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = distZ ((dAlpha a A : ℝ) * θ i₀) := ⟨_, rfl⟩
  rw [← hδd]
  have hδ0 : 0 ≤ δ := by rw [hδd]; exact costk_distZ_nonneg _
  have hδh : δ ≤ 1 / 2 := by rw [hδd]; exact costk_distZ_le_half _
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hδ0 hδh 2
    norm_num at this ⊢; linarith
  have hνM : ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω), ν Set.univ ≤ ENNReal.ofReal M →
      (ν Set.univ).toReal ≤ M' := fun ν hν =>
    (ENNReal.toReal_le_of_le_ofReal hM' (hν.trans (ENNReal.ofReal_le_ofReal
      (by rw [hM'd]; exact le_max_left _ _))))
  -- the trivial case `δ = 0`
  by_cases hδ : δ = 0
  · refine ⟨Set.univ, 1, MeasurableSet.univ, zero_le_one,
      fun c _ => costk_A1_le_one _ _ _, fun ν hν Φ _ _ => ?_⟩
    rw [Set.compl_univ, Set.preimage_empty, measure_empty, ENNReal.toReal_zero, add_zero,
      one_mul]
    rw [show -(κ * δ ^ 2) = 0 by rw [hδ]; ring, Real.rpow_zero, mul_one]
    linarith [hνM ν hν]
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
  -- a value `s ∈ ℋ` with `‖s θ‖ ≥ δ / K'`
  obtain ⟨s, hsℋ, hsδ⟩ : ∃ s ∈ ℋ, δ / K' ≤ distZ (s * θ i₀) := by
    by_contra hcon
    push Not at hcon
    have h1 := hbez (θ i₀) (δ / K') (div_nonneg hδ0 hK'.le) fun x hx => (hcon x hx).le
    rw [hℋ, ← hδd] at h1
    have h2 : Kb * (δ / K') < δ := by
      rw [mul_div_assoc', div_lt_iff₀ hK', hK'd]; nlinarith
    linarith
  have hs1 : 1 ≤ s := by rw [hℋd] at hsℋ; exact (mem_Icc.mp (mem_filter.mp hsℋ).1).1
  -- the centers
  obtain ⟨T, hT, hsepT, hcardT⟩ := costk_centres hc₀ (hden s hsℋ) g Kc (by omega) h
  rw [← hc₁d, ← hC₁d] at hcardT
  obtain ⟨n, hnd⟩ : ∃ n, n = T.card := ⟨_, rfl⟩
  rw [← hnd] at hcardT
  obtain ⟨L, hLd⟩ : ∃ L, L = n / (2 * (R + 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨hnm, hnL⟩ := costk_bad_card hLd
  obtain ⟨m, hmd⟩ : ∃ m, m = n - R * (L - 1) := ⟨_, rfl⟩
  rw [← hmd] at hnm
  obtain ⟨β, hβd⟩ : ∃ β, β = distZ (s * θ i₀) ^ 2 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβd]; exact sq_nonneg _
  have hβ4 : β ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (costk_distZ_nonneg _) (costk_distZ_le_half (s * θ i₀)) 2
    rw [hβd]; norm_num at this ⊢; linarith
  have hβδ : δ ^ 2 / K' ^ 2 ≤ β := by
    rw [hβd, ← div_pow]; exact pow_le_pow_left₀ (div_nonneg hδ0 hK'.le) hsδ 2
  have hγβ : β ≤ 1 - Real.exp (-2 * β) := costk_one_sub_exp hβ0 hβ4
  have hγ0 := Real.exp_pos (-2 * β)
  have hρ1 : ρ ≤ 1 := by
    rw [hρd]; unfold costkRho
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ (2 * B + 1) := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨x, hxd⟩ : ∃ x, x = (1 - Real.exp (-2 * β)) * ρ ^ 2 := ⟨_, rfl⟩
  have hx1 : x ≤ 1 := by
    have h1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h2 : 1 - Real.exp (-2 * β) ≤ 1 := by linarith
    rw [hxd]
    calc (1 - Real.exp (-2 * β)) * ρ ^ 2 ≤ 1 * 1 := mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hx0 : β * ρ ^ 2 ≤ x := by rw [hxd]; exact mul_le_mul_of_nonneg_right hγβ (sq_nonneg _)
  have hx0' : 0 ≤ 1 - x := by linarith
  refine ⟨costkGoodSet a i₀ T U D B s L, (1 - x) ^ m,
    costk_goodSet_measurable hb i₀ T U D B s L, pow_nonneg hx0' _,
    fun c hc => ?_, fun ν hν Φ hΦ0 harc => ?_⟩
  · have hT' : ∀ k ∈ T, a (k + 1) = s ∧ B + 2 ≤ k ∧ k + B < h := fun k hk => by
      have := hT k hk; refine ⟨this.1, by omega, by omega⟩
    have hb' := costk_goodSet_bound (A := A) (h := h) hb (show 3 ≤ U by omega)
      (show U ≤ B by omega) (show 1 ≤ D by omega) (show D % 2 = 1 by omega)
      (show D + 1 ≤ B by omega) (show 10 ≤ B by omega) hs1 hcard T hT'
      (fun k hk k' hk' hl => by have := hsepT k hk k' hk' hl; omega) i₀ θ hc
    rw [← hρd, ← hβd, ← hxd, ← hnd, ← hmd] at hb'
    exact hb'
  -- the good part
  have hgood : (1 - x) ^ m ≤ E₁ * Q ^ (-(κ * δ ^ 2)) := by
    refine (costk_pow_exp hx1 m).trans ?_
    have h1 := costk_arith_good (h := (h : ℝ)) hβ0 hx0 hnm (Nat.cast_nonneg n) hcardT hβδ hδ2
      hK' hC₁
    rw [← hκ₁d] at h1
    calc Real.exp (-(x * m)) ≤ Real.exp (-(κ₁ * δ ^ 2 * h) + ρ ^ 2 * C₁ / (8 * K' ^ 2)) :=
          Real.exp_le_exp.mpr h1
      _ = E₁ * Real.exp (-(κ₁ * δ ^ 2 * h)) := by rw [Real.exp_add, hE₁d]; ring
      _ ≤ E₁ * Q ^ (-(κ * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (costk_exp_rpow hQ (sq_nonneg δ) hκ0 hκΛ1 hlog) hE₁
  -- the exceptional part
  have hexc := costk_goodSet_exc (A := A) hb hΦ0 hC' hQ0.le
    (fun i hi => costk_arc_mono hQ0.le (by rw [hC'd]; exact le_max_left _ _) (harc i hi))
    (U := U) (D := D) (B := B) (s := s) (e := e) (N := h - 1) hU hD hB hcard T
    (fun k hk => by have := hT k hk; exact ⟨by omega, by omega⟩)
    (fun k hk k' hk' hl => by have := hsepT k hk k' hk' hl; omega) L
  rw [← hnd] at hexc
  have hτ := costk_tau_small A R
  rw [← he] at hτ
  have hy0 : (0 : ℝ) ≤ 8 * (A + 1) * (34 / 2 ^ e) := by positivity
  have hpow1 : (2 : ℝ) ^ n * (8 * (A + 1) * (34 / 2 ^ e)) ^ L ≤ E₂ * Q ^ (-(κ * δ ^ 2)) := by
    have h4 := costk_arith_dev hc₁ hδ2 (Nat.cast_nonneg h) hcardT
    rw [← hκ₂d] at h4
    calc (2 : ℝ) ^ n * (8 * (A + 1) * (34 / 2 ^ e)) ^ L ≤ Real.exp (-(n * Real.log 2)) :=
          costk_arith_pow hy0 hτ hnL
      _ ≤ Real.exp (-(κ₂ * δ ^ 2 * h) + C₁ * Real.log 2) := Real.exp_le_exp.mpr h4
      _ = E₂ * Real.exp (-(κ₂ * δ ^ 2 * h)) := by rw [Real.exp_add, hE₂d]; ring
      _ ≤ E₂ * Q ^ (-(κ * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (costk_exp_rpow hQ (sq_nonneg δ) hκ0 hκΛ2 hlog) hE₂
  have hpow2 : (q a (h - 1) : ℝ) * Q ^ (-3 : ℝ) ≤ Q ^ (-(κ * δ ^ 2)) :=
    costk_arith_q hQ hqh1 hκ8 hδ2
  have hQp : 0 ≤ Q ^ (-(κ * δ ^ 2)) := Real.rpow_nonneg hQ0.le _
  have hexcR : (ν (Φ ⁻¹' (costkGoodSet a i₀ T U D B s L)ᶜ)).toReal ≤
      R * C' * (E₂ + 1) * Q ^ (-(κ * δ ^ 2)) := by
    have hX : 0 ≤ C' * (2 ^ n * (8 * (A + 1) * (34 / 2 ^ e)) ^ L +
        q a (h - 1) * Q ^ (-3 : ℝ)) := by positivity
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hexc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX, ENNReal.toReal_natCast] at h1
    refine h1.trans ?_
    have h2 : C' * (2 ^ n * (8 * (A + 1) * (34 / 2 ^ e)) ^ L + q a (h - 1) * Q ^ (-3 : ℝ)) ≤
        C' * ((E₂ + 1) * Q ^ (-(κ * δ ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hC'
    calc (R : ℝ) * (C' * (2 ^ n * (8 * (A + 1) * (34 / 2 ^ e)) ^ L +
          q a (h - 1) * Q ^ (-3 : ℝ)))
        ≤ R * (C' * ((E₂ + 1) * Q ^ (-(κ * δ ^ 2)))) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = R * C' * (E₂ + 1) * Q ^ (-(κ * δ ^ 2)) := by ring
  have hνR := hνM ν hν
  have hνR0 : 0 ≤ (ν Set.univ).toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ (1 - x) ^ m := pow_nonneg hx0' _
  have k1 : (1 - x) ^ m * (ν Set.univ).toReal ≤ E₁ * Q ^ (-(κ * δ ^ 2)) * M' :=
    mul_le_mul hgood hνR hνR0 (mul_nonneg hE₁ hQp)
  have k2 : (M' * E₁ + R * C' * (E₂ + 1)) * Q ^ (-(κ * δ ^ 2)) ≤
      (M' * E₁ + R * C' * (E₂ + 1) + M') * Q ^ (-(κ * δ ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) hQp
  have k3 : E₁ * Q ^ (-(κ * δ ^ 2)) * M' + R * C' * (E₂ + 1) * Q ^ (-(κ * δ ^ 2)) =
      (M' * E₁ + R * C' * (E₂ + 1)) * Q ^ (-(κ * δ ^ 2)) := by ring
  linarith

end GelfondSarnak.PisotNumeration.COst
