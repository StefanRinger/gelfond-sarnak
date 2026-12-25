import GelfondSarnak.AutomaticOrbits.OrbitPowerInterfaces
import GelfondSarnak.AutomaticOrbits.OrbitPowerGRH
import GelfondSarnak.AutomaticOrbits.OrbitCoreMain

/-!
# The twisted growing-cylinder estimate from its level form

As `orbitCore_of_level` (module `OrbitCoreMain`), with `V = X^θ`, `κ = θ/8`; in addition a
progression cut of modulus `m > X^θ` is bounded trivially (at most `X^{1−θ} + 1` terms), and a
cut of modulus `m ≤ X^θ` is absorbed into the exponents `γ − θ`, `η₀ − θ`.

* `orbitPowerCore_of_level : OrbitPowerLevelStatement → OrbitPowerCoreStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitPowerMain

/-- The trivial bound of a twisted sum of a bounded window function over a finite set. -/
theorem trivial_cut_bound {α : Type*} (u : ArithmeticWeight)
    (hu : u = .moebius ∨ u = .liouville) (Q₀ : Polynomial ℝ) (g : ℕ → α) (G : α → ℂ)
    (hG : ∀ w, ‖G w‖ ≤ 1) (I : Finset ℕ) :
    ‖∑ n ∈ I, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * G (g n)‖ ≤ (I.card : ℝ) := by
  calc ‖∑ n ∈ I, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * G (g n)‖
      ≤ ∑ n ∈ I, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * G (g n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ I, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_mul, OrbitPowerG.norm_eR_eq_one, mul_one]
        have h1 := GRH.signedWeight_norm_le_one u hu n
        have h2 := hG (g n)
        nlinarith [norm_nonneg ((u.value n : ℂ)), norm_nonneg (G (g n))]
    _ = (I.card : ℝ) := by simp

/-- A progression cut has at most `X` elements in `[1, ⌊X⌋]`. -/
theorem cut_card_le_X (cut : ProgressionCut) {X : ℝ} (hX : 0 ≤ X) :
    ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
  have hsub : cut.indices ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := fun n hn =>
    Finset.mem_Icc.2 ((OrbitPowerG.mem_cut_indices cut _ n).1 hn).1
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((cut.indices ⌊X⌋₊).card : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (h1.trans (by omega))
  exact h2.trans (Nat.floor_le hX)

/-- The exponent bookkeeping for `θ ≤ min(γ/(6T), η₀/(2T))`, `T = t' + 1`. -/
theorem exponent_split {t' : ℕ} {θ γ η₀ T : ℝ} (hθ : 0 < θ) (hTdef : T = (t' : ℝ) + 1)
    (hθγ : θ ≤ γ / (6 * T)) (hθη : θ ≤ η₀ / (2 * T)) :
    3 * θ * t' ≤ (γ - θ) / 2 ∧ θ * t' ≤ (η₀ - θ) / 2 ∧ 0 < γ - θ ∧ 0 < η₀ - θ := by
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have e : θ * t' + θ = θ * T := by rw [hTdef]; ring
  have a : θ * T ≤ γ / 6 := by
    rw [le_div_iff₀ (by positivity)] at hθγ
    linarith
  have b : θ * T ≤ η₀ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hθη
    linarith
  have ht : 0 ≤ θ * t' := mul_nonneg hθ.le (Nat.cast_nonneg _)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A cut of modulus `m > X^θ` has at most `2 X^{1−η}` elements in `[1, X]` (`η ≤ θ`). -/
theorem large_modulus_card (cut : ProgressionCut) {X θ η : ℝ} (hX1 : 1 ≤ X)
    (hmbig : X ^ θ < (cut.modulus : ℝ)) (hηθ : η ≤ θ) (hη2 : η ≤ 1 / 2) :
    ((cut.indices ⌊X⌋₊).card : ℝ) ≤ 2 * X ^ (1 - η) := by
  have hX0 : 0 < X := by linarith
  have hc := OrbitPowerG.cut_card_le cut ⌊X⌋₊
  have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
  have hXθ0 : 0 < X ^ θ := Real.rpow_pos_of_pos hX0 θ
  have hdiv : ((⌊X⌋₊ : ℕ) : ℝ) / cut.modulus ≤ X ^ (1 - θ) := by
    rw [div_le_iff₀ (hXθ0.trans hmbig)]
    calc ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := hNX
      _ = X ^ (1 - θ) * X ^ θ := by rw [← Real.rpow_add hX0]; simp
      _ ≤ X ^ (1 - θ) * cut.modulus :=
          mul_le_mul_of_nonneg_left hmbig.le (Real.rpow_nonneg hX0.le _)
  have h1X : (1 : ℝ) ≤ X ^ (1 - η) := Real.one_le_rpow hX1 (by linarith)
  have hθη2 : X ^ (1 - θ) ≤ X ^ (1 - η) := OrbitCoreMain.rpow_le_rpow_exp hX1 (by linarith)
  linarith

/-- The level terms with a cut of modulus `m ≤ X^θ` (absorbed into `γ − θ`, `η₀ − θ`). -/
theorem modulus_terms_le {t' : ℕ} (Q : Fin t' → ℕ) (l : Fin t' → ℕ) {X θ γ η₀ β η s m : ℝ}
    (hX1 : 1 ≤ X) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hs1 : 1 ≤ s) (hβ : 0 < β)
    (h3 : 3 * θ * t' ≤ (γ - θ) / 2) (h1 : θ * t' ≤ (η₀ - θ) / 2) (hηγ : η ≤ (γ - θ) / 2)
    (hηη₀ : η ≤ (η₀ - θ) / 2)
    (hηβ : η ≤ θ * β / 2) (hη2 : η ≤ 1 / 2) (hηs : η ≤ 1 / (2 * s))
    (hlV : ∀ c, (Q c : ℝ) ^ l c ≤ X ^ θ) (hlbig : ∀ c, X ^ (θ / 2) ≤ (Q c : ℝ) ^ l c)
    (hm : m ≤ X ^ θ) :
    m * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) + (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀)) +
      ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
        X * ((Q c : ℝ) ^ l c / X) ^ (s⁻¹)) ≤ (2 + 3 * t') * X ^ (1 - η) := by
  have hX0 : 0 < X := by linarith
  have hlpos : ∀ c, 0 < (Q c : ℝ) ^ l c := fun c =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) (hlbig c)
  have hPr0 : 0 ≤ ∏ c, (Q c : ℝ) ^ l c := Finset.prod_nonneg fun c _ => (hlpos c).le
  have habs : m * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
      (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀)) ≤
      (∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - (γ - θ)) +
        (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - (η₀ - θ)) := by
    have e1 : X ^ θ * X ^ (1 - γ) = X ^ (1 - (γ - θ)) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have e2 : X ^ θ * X ^ (1 - η₀) = X ^ (1 - (η₀ - θ)) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have hA0 : 0 ≤ (∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
        (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀) := by positivity
    calc m * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
          (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀))
        ≤ X ^ θ * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
          (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀)) := mul_le_mul_of_nonneg_right hm hA0
      _ = (∏ c, (Q c : ℝ) ^ l c) ^ 3 * (X ^ θ * X ^ (1 - γ)) +
          (∏ c, (Q c : ℝ) ^ l c) * (X ^ θ * X ^ (1 - η₀)) := by ring
      _ = _ := by rw [e1, e2]
  have hterms := OrbitCoreMain.level_terms_le Q l hX1 hθ hθ4 hs1 hβ h3 h1 hηγ hηη₀ hηβ hη2 hηs
    hlV hlbig
  linarith

end OrbitPowerMain

open OrbitCoreMain OrbitPowerMain

/-- The twisted growing-cylinder power saving from its level form (choice `V = X^θ`,
`κ = θ/8`; a cut of modulus `m > X^θ` has at most `2X^{1−θ}` elements). -/
theorem orbitPowerCore_of_level (h : OrbitPowerLevelStatement) : OrbitPowerCoreStatement := by
  intro t t' Q hQ hind S _ _ M o hzero P hP hdeg hPn Cb hCb k
  obtain ⟨A, γ, η₀, β, hA, hγ, hη₀, hβ, hlev⟩ :=
    h t t' Q hQ hind S M o hzero P hP hdeg hPn Cb hCb k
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
  obtain ⟨h3', h1', hγ', hη₀'⟩ := exponent_split (t' := t') hθ hTdef hθγ hθη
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
  set η : ℝ := min ((γ - θ) / 2) (min ((η₀ - θ) / 2) (min (θ * β / 2) (min (1 / 2)
    (min (1 / (2 * s)) θ)))) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) hθ))))
  have hηγ : η ≤ (γ - θ) / 2 := min_le_left _ _
  have hηη₀ : η ≤ (η₀ - θ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηβ : η ≤ θ * β / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη2 : η ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηs : η ≤ 1 / (2 * s) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hηθ : η ≤ θ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨κ, η, A * (2 + 3 * t') + X₀ ^ η + 2, hκ, hη, ?_⟩
  intro X hX H hH1 hHX b hb G hG u hu cut hcut Q₀ hQ₀
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXη : 0 ≤ X ^ (1 - η) := by positivity
  have hX₀η : 0 ≤ X₀ ^ η := by positivity
  have hAt : 0 ≤ A * (2 + 3 * t') := by positivity
  by_cases hsmall : X < X₀
  · -- bounded range: the trivial bound
    have htriv := trivial_cut_bound u hu Q₀
      (fun n => fun c (j : Fin H) => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))
      G hG (cut.indices ⌊X⌋₊)
    have hXsplit : X = X ^ η * X ^ (1 - η) := by
      rw [← Real.rpow_add hX0]; simp
    have hXη' : X ^ η ≤ X₀ ^ η := Real.rpow_le_rpow hX0.le hsmall.le hη.le
    calc _ ≤ ((cut.indices ⌊X⌋₊).card : ℝ) := htriv
      _ ≤ X := cut_card_le_X cut hX0.le
      _ = X ^ η * X ^ (1 - η) := hXsplit
      _ ≤ X₀ ^ η * X ^ (1 - η) := mul_le_mul_of_nonneg_right hXη' hXη
      _ ≤ (A * (2 + 3 * t') + X₀ ^ η + 2) * X ^ (1 - η) := by nlinarith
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
      have hmul : 2 * (Q c : ℝ) * X ^ (θ / 2) ≤ X ^ (θ / 2) * X ^ (θ / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hXθ2'
      linarith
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
    have hK2 : (2 : ℝ) ≤ A * (2 + 3 * t') + X₀ ^ η + 2 := by linarith
    by_cases hmbig : X ^ θ < (cut.modulus : ℝ)
    · -- a cut of large modulus: the trivial bound
      have htriv := trivial_cut_bound u hu Q₀
        (fun n => fun c (j : Fin H) =>
          (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))
        G hG (cut.indices ⌊X⌋₊)
      have hc := large_modulus_card cut hX1 hmbig hηθ hη2
      calc _ ≤ ((cut.indices ⌊X⌋₊).card : ℝ) := htriv
        _ ≤ 2 * X ^ (1 - η) := hc
        _ ≤ (A * (2 + 3 * t') + X₀ ^ η + 2) * X ^ (1 - η) :=
            mul_le_mul_of_nonneg_right hK2 hXη
    push Not at hmbig
    have hmain := hlev X hX l hl2 H hH1 hH4 b hb G hG u hu cut hcut Q₀ hQ₀
    refine hmain.trans ?_
    have hterms' := modulus_terms_le Q l hX1 hθ hθ4 hs1 hβ h3' h1' hηγ hηη₀ hηβ hη2 hηs hlV
      hlbig hmbig
    refine le_trans (mul_le_mul_of_nonneg_left hterms' hA) ?_
    have hfin : A * ((2 + 3 * t') * X ^ (1 - η)) = A * (2 + 3 * t') * X ^ (1 - η) := by ring
    rw [hfin]
    apply mul_le_mul_of_nonneg_right _ hXη
    linarith

end GelfondSarnak.AutomaticOrbits
