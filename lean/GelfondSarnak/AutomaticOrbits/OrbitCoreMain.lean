import GelfondSarnak.AutomaticOrbits.OrbitCoreInterfaces
import GelfondSarnak.GRH.PolynomialBase

/-!
# The growing-cylinder estimate from its level form

Paper, proof of Corollary `cor:automatic-rate`, last paragraph: "Take `V = X^θ`,
`θ = min(1/10, η₀/(4t'), γ/(8t'))` and `κ = θ/8`. Then `R ≤ X^γ` eventually,
`V^{2t'}X^{−γ} ≤ X^{−3γ/4}` and `H = ⌊X^κ⌋` meets the bound above. … enlarge the constant on
bounded ranges."

Here `l_c = ⌊log_{Q_c} ⌊X^θ⌋⌋`, `θ = min(1/4, γ/(6(t'+1)), η₀/(2(t'+1)))`, `κ = θ/8`; small `X`
are handled by the trivial bound.

* `orbitCore_of_level : OrbitCoreLevelStatement → OrbitCoreStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitCoreMain

theorem floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.mpr hx
  linarith

theorem rpow_le_rpow_exp {X a b : ℝ} (hX : 1 ≤ X) (hab : a ≤ b) : X ^ a ≤ X ^ b :=
  Real.rpow_le_rpow_of_exponent_le hX hab

/-- The trivial bound of a signed sum of a bounded window function. -/
theorem trivial_sum_bound {α : Type*} (u : ArithmeticWeight)
    (hu : u = .moebius ∨ u = .liouville) (g : ℕ → α) (G : α → ℂ) (hG : ∀ w, ‖G w‖ ≤ 1)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) :
    ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * G (g n)‖ ≤ m₂ := by
  calc ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * G (g n)‖
      ≤ ∑ n ∈ Finset.Icc m₁ m₂, ‖(u.value n : ℂ) * G (g n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc m₁ m₂, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul]
        have h1 := GRH.signedWeight_norm_le_one u hu n
        have h2 := hG (g n)
        nlinarith [norm_nonneg ((u.value n : ℂ)), norm_nonneg (G (g n))]
    _ = ((Finset.Icc m₁ m₂).card : ℝ) := by simp
    _ ≤ m₂ := by
        rw [Nat.card_Icc]
        exact_mod_cast (show m₂ + 1 - m₁ ≤ m₂ by omega)

/-- The bookkeeping of exponents in the proof of `cor:automatic-rate`, for `Q_c^{l_c} ∈
[X^{θ/2}, X^θ]`. -/
theorem level_terms_le {t' : ℕ} (Q : Fin t' → ℕ) (l : Fin t' → ℕ) {X θ γ η₀ β η s : ℝ}
    (hX1 : 1 ≤ X) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hs1 : 1 ≤ s) (hβ : 0 < β)
    (h3 : 3 * θ * t' ≤ γ / 2) (h1 : θ * t' ≤ η₀ / 2) (hηγ : η ≤ γ / 2) (hηη₀ : η ≤ η₀ / 2)
    (hηβ : η ≤ θ * β / 2) (hη2 : η ≤ 1 / 2) (hηs : η ≤ 1 / (2 * s))
    (hlV : ∀ c, (Q c : ℝ) ^ l c ≤ X ^ θ) (hlbig : ∀ c, X ^ (θ / 2) ≤ (Q c : ℝ) ^ l c) :
    (∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) + (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀) +
      ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹)) ≤ (2 + 3 * t') * X ^ (1 - η) := by
  have hX0 : 0 < X := by linarith
  have hlpos : ∀ c, 0 < (Q c : ℝ) ^ l c := fun c =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) (hlbig c)
  set Pr : ℝ := ∏ c, (Q c : ℝ) ^ l c with hPrdef
  have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun c _ => (hlpos c).le
  have hPrX : Pr ≤ X ^ (θ * t') := by
    calc Pr ≤ ∏ _c : Fin t', X ^ θ := Finset.prod_le_prod₀ (fun c _ => (hlpos c).le)
          fun c _ => hlV c
      _ = X ^ (θ * t') := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hX0.le]
  have hT1 : Pr ^ 3 * X ^ (1 - γ) ≤ X ^ (1 - η) := by
    calc Pr ^ 3 * X ^ (1 - γ) ≤ (X ^ (θ * t')) ^ 3 * X ^ (1 - γ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPr0 hPrX 3) (by positivity)
      _ = X ^ (3 * θ * t' + (1 - γ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
          push_cast
          ring_nf
      _ ≤ X ^ (1 - η) := rpow_le_rpow_exp hX1 (by linarith)
  have hT2 : Pr * X ^ (1 - η₀) ≤ X ^ (1 - η) := by
    calc Pr * X ^ (1 - η₀) ≤ X ^ (θ * t') * X ^ (1 - η₀) :=
          mul_le_mul_of_nonneg_right hPrX (by positivity)
      _ = X ^ (θ * t' + (1 - η₀)) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (1 - η) := rpow_le_rpow_exp hX1 (by linarith)
  have hT3 : ∀ c, X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
      X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹) ≤ 3 * X ^ (1 - η) := fun c => by
    have hXθ2 : 0 < X ^ (θ / 2) := Real.rpow_pos_of_pos hX0 _
    have ha : X * ((Q c : ℝ) ^ l c) ^ (-β) ≤ X ^ (1 - η) := by
      have hb0 : -β ≤ 0 := by linarith
      have h1 : ((Q c : ℝ) ^ l c) ^ (-β) ≤ (X ^ (θ / 2)) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hXθ2 (hlbig c) hb0
      have he : X * (X ^ (θ / 2)) ^ (-β) = X ^ (1 - θ * β / 2) := by
        rw [← Real.rpow_mul hX0.le, show 1 - θ * β / 2 = 1 + θ / 2 * -β by ring,
          Real.rpow_add hX0, Real.rpow_one]
      have hle : 1 - θ * β / 2 ≤ 1 - η := by linarith
      calc X * ((Q c : ℝ) ^ l c) ^ (-β) ≤ X * (X ^ (θ / 2)) ^ (-β) :=
            mul_le_mul_of_nonneg_left h1 hX0.le
        _ = X ^ (1 - θ * β / 2) := he
        _ ≤ X ^ (1 - η) := rpow_le_rpow_exp hX1 hle
    have hb' : (Q c : ℝ) ^ l c ≤ X ^ (1 - η) := by
      have hle : θ ≤ 1 - η := by linarith
      exact (hlV c).trans (rpow_le_rpow_exp hX1 hle)
    have hc : X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹) ≤ X ^ (1 - η) := by
      have hs0 : 0 < s := by linarith
      have hq0 : 0 ≤ (Q c : ℝ) ^ l c / X := div_nonneg (hlpos c).le hX0.le
      have h1 : ((Q c : ℝ) ^ l c / X) ^ (s⁻¹) ≤ (X ^ θ / X) ^ (s⁻¹) :=
        Real.rpow_le_rpow hq0 (div_le_div_of_nonneg_right (hlV c) hX0.le) (inv_nonneg.mpr hs0.le)
      have h2 : (X ^ θ / X) ^ (s⁻¹) = X ^ ((θ - 1) * s⁻¹) := by
        rw [← Real.rpow_sub_one hX0.ne', ← Real.rpow_mul hX0.le]
      have h3' : η ≤ (1 - θ) * s⁻¹ := by
        have h4 : 1 / (2 * s) ≤ (1 - θ) * s⁻¹ := by
          rw [one_div, mul_inv]
          have : (2 : ℝ)⁻¹ ≤ 1 - θ := by norm_num; linarith
          calc (2 : ℝ)⁻¹ * s⁻¹ ≤ (1 - θ) * s⁻¹ :=
                mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hs0.le)
            _ = (1 - θ) * s⁻¹ := rfl
        linarith
      have hle : 1 + (θ - 1) * s⁻¹ ≤ 1 - η := by linarith
      calc X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹) ≤ X * X ^ ((θ - 1) * s⁻¹) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hX0.le
        _ = X ^ (1 + (θ - 1) * s⁻¹) := by rw [Real.rpow_add hX0, Real.rpow_one]
        _ ≤ X ^ (1 - η) := rpow_le_rpow_exp hX1 hle
    linarith
  have hsum : ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
      X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹)) ≤ 3 * t' * X ^ (1 - η) := by
    calc _ ≤ ∑ _c : Fin t', 3 * X ^ (1 - η) := Finset.sum_le_sum fun c _ => hT3 c
      _ = 3 * t' * X ^ (1 - η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  nlinarith

end OrbitCoreMain

open OrbitCoreMain

/-- Paper: proof of Corollary `cor:automatic-rate` (choice `V = X^θ`, `κ = θ/8`): the
growing-cylinder power saving `OrbitCoreStatement` follows from its level form. -/
theorem orbitCore_of_level (h : OrbitCoreLevelStatement) : OrbitCoreStatement := by
  intro t t' Q hQ hind S _ _ M o hzero P hP hdeg hPn Cb hCb
  obtain ⟨A, γ, η₀, β, hA, hγ, hη₀, hβ, hlev⟩ :=
    h t t' Q hQ hind S M o hzero P hP hdeg hPn Cb hCb
  set s : ℕ := P.natDegree with hsdef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hdeg
  have hs0 : (0 : ℝ) < s := by linarith
  set T : ℝ := (t' : ℝ) + 1 with hTdef
  have hT : (1 : ℝ) ≤ T := by linarith [(Nat.cast_nonneg t' : (0 : ℝ) ≤ t')]
  have hT0 : (0 : ℝ) < T := by linarith
  set θ : ℝ := min (1 / 4) (min (γ / (6 * T)) (η₀ / (2 * T))) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθγ : θ ≤ γ / (6 * T) := (min_le_right _ _).trans (min_le_left _ _)
  have hθη : θ ≤ η₀ / (2 * T) := (min_le_right _ _).trans (min_le_right _ _)
  have ht'T : (t' : ℝ) ≤ T := by linarith
  have h3 : 3 * θ * t' ≤ γ / 2 := by
    have : θ * T ≤ γ / 6 := by
      rw [le_div_iff₀ (by positivity)] at hθγ
      linarith
    nlinarith [(Nat.cast_nonneg t' : (0 : ℝ) ≤ t')]
  have h1 : θ * t' ≤ η₀ / 2 := by
    have : θ * T ≤ η₀ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hθη
      linarith
    nlinarith [(Nat.cast_nonneg t' : (0 : ℝ) ≤ t')]
  set κ : ℝ := θ / 8 with hκdef
  have hκ : 0 < κ := by positivity
  set qmax : ℝ := 1 + ∑ c, (Q c : ℝ) with hqmax
  have hqc : ∀ c, (Q c : ℝ) ≤ qmax := fun c => by
    have := Finset.single_le_sum (f := fun c => (Q c : ℝ)) (fun c _ => Nat.cast_nonneg _)
      (Finset.mem_univ c)
    linarith
  have hqmax1 : 1 ≤ qmax := by
    have : 0 ≤ ∑ c, (Q c : ℝ) := Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
    linarith
  set X₀ : ℝ := max 2 ((2 * qmax) ^ (2 / θ)) with hX₀def
  have hX₀2 : 2 ≤ X₀ := le_max_left _ _
  set η : ℝ := min (γ / 2) (min (η₀ / 2) (min (θ * β / 2) (min (1 / 2) (1 / (2 * s)))))
    with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by norm_num) (by positivity))))
  have hηγ : η ≤ γ / 2 := min_le_left _ _
  have hηη₀ : η ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηβ : η ≤ θ * β / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη2 : η ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηs : η ≤ 1 / (2 * s) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨κ, η, A * (2 + 3 * t') + X₀ ^ η, hκ, hη, ?_⟩
  intro X hX H hH1 hHX b hb G hG u hu m₁ m₂ hm₁ hm₂
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXη : 0 ≤ X ^ (1 - η) := by positivity
  have hX₀η : 0 ≤ X₀ ^ η := by positivity
  have hAt : 0 ≤ A * (2 + 3 * t') := by positivity
  by_cases hsmall : X < X₀
  · -- bounded range: the trivial bound
    have htriv := trivial_sum_bound u hu
      (fun n => fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))
      G hG m₁ m₂ hm₁
    have hXsplit : X = X ^ η * X ^ (1 - η) := by
      rw [← Real.rpow_add hX0]; simp
    have hXη' : X ^ η ≤ X₀ ^ η := Real.rpow_le_rpow hX0.le hsmall.le hη.le
    calc _ ≤ (m₂ : ℝ) := htriv
      _ ≤ X := hm₂
      _ = X ^ η * X ^ (1 - η) := hXsplit
      _ ≤ X₀ ^ η * X ^ (1 - η) := mul_le_mul_of_nonneg_right hXη' hXη
      _ ≤ (A * (2 + 3 * t') + X₀ ^ η) * X ^ (1 - η) := by nlinarith
  · push Not at hsmall
    -- the levels
    have hXθ1 : 1 ≤ X ^ θ := Real.one_le_rpow hX1 hθ.le
    set V : ℕ := ⌊X ^ θ⌋₊ with hVdef
    have hV1 : 1 ≤ V := Nat.one_le_floor_iff _ |>.mpr hXθ1
    have hVX : (V : ℝ) ≤ X ^ θ := Nat.floor_le (by positivity)
    have hVhalf : X ^ θ / 2 ≤ (V : ℝ) := floor_ge_half hXθ1
    set l : Fin t' → ℕ := fun c => Nat.log (Q c) V with hldef
    have hlV : ∀ c, ((Q c : ℝ) ^ l c) ≤ X ^ θ := fun c => by
      have := Nat.pow_log_le_self (Q c) (show V ≠ 0 by omega)
      have h' : ((Q c ^ l c : ℕ) : ℝ) ≤ V := by exact_mod_cast this
      push_cast at h'
      linarith
    have hlpos : ∀ c, (0 : ℝ) < (Q c : ℝ) ^ l c := fun c =>
      pow_pos (by have := hQ c; positivity) _
    have hXθ2 : 2 * qmax ≤ X ^ (θ / 2) := by
      have hX₀' : (2 * qmax) ^ (2 / θ) ≤ X := (le_max_right _ _).trans hsmall
      calc 2 * qmax = ((2 * qmax) ^ (2 / θ)) ^ (θ / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            rw [show 2 / θ * (θ / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ X ^ (θ / 2) := Real.rpow_le_rpow (by positivity) hX₀' (by positivity)
    have hlbig : ∀ c, X ^ (θ / 2) ≤ (Q c : ℝ) ^ l c := fun c => by
      have hlt := Nat.lt_pow_succ_log_self (show 1 < Q c by have := hQ c; omega) V
      have h' : (V : ℝ) < (Q c : ℝ) * (Q c : ℝ) ^ l c := by
        have : ((V : ℕ) : ℝ) < ((Q c ^ (l c + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this
        rw [pow_succ] at this
        linarith
      have hQ0 : (0 : ℝ) < Q c := by have := hQ c; positivity
      have hsplit : X ^ θ = X ^ (θ / 2) * X ^ (θ / 2) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hXθ2' : 0 ≤ X ^ (θ / 2) := by positivity
      have hQq := hqc c
      -- X^θ/2 < Q·Q^l and 2Q ≤ X^{θ/2}
      by_contra hcon
      push Not at hcon
      have : X ^ θ / 2 < (Q c : ℝ) * X ^ (θ / 2) :=
        lt_of_le_of_lt hVhalf (h'.trans_le (mul_le_mul_of_nonneg_left hcon.le hQ0.le))
      rw [hsplit] at this
      nlinarith
    have hl2 : ∀ c, (Q c : ℝ) ^ (2 * l c) ≤ X := fun c => by
      rw [pow_mul', sq]
      calc (Q c : ℝ) ^ l c * (Q c : ℝ) ^ l c ≤ X ^ θ * X ^ θ :=
            mul_le_mul (hlV c) (hlV c) (hlpos c).le (by positivity)
        _ = X ^ (2 * θ) := by rw [← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ (1 : ℝ) := rpow_le_rpow_exp hX1 (by linarith)
        _ = X := Real.rpow_one X
    have hH4 : ∀ c, H ^ 4 ≤ Q c ^ l c := fun c => by
      have hH4r : ((H : ℝ)) ^ 4 ≤ X ^ (θ / 2) := by
        calc ((H : ℝ)) ^ 4 ≤ (X ^ κ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHX 4
          _ = X ^ (θ / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
              congr 1
              simp only [hκdef]
              push_cast
              ring
      have : ((H ^ 4 : ℕ) : ℝ) ≤ ((Q c ^ l c : ℕ) : ℝ) := by
        push_cast
        exact hH4r.trans (hlbig c)
      exact_mod_cast this
    have hmain := hlev X hX l hl2 H hH1 hH4 b hb G hG u hu m₁ m₂ hm₁ hm₂
    refine hmain.trans ?_
    have hterms := level_terms_le Q l hX1 hθ hθ4 hs1 hβ h3 h1 hηγ hηη₀ hηβ hη2 hηs hlV hlbig
    refine le_trans (mul_le_mul_of_nonneg_left hterms hA) ?_
    have hfin : A * ((2 + 3 * t') * X ^ (1 - η)) = A * (2 + 3 * t') * X ^ (1 - η) := by ring
    rw [hfin]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hX₀η) hXη

end GelfondSarnak.AutomaticOrbits
