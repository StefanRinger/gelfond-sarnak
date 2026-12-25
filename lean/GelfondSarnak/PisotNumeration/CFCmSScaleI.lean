import GelfondSarnak.PisotNumeration.CFCmSSysII

/-!
# Numerical bookkeeping and the Type I box bound at one scale

Paper, proof of Proposition `c:finite-state-comparison`:

* the number of paths is bounded in terms of `ε` only (`cfcmS_card_C`, `cfcmS_card_O`), the
  frozen high part lies below the arguments (`cfcmS_poly_low`, `cfcmS_low_aux`), and the
  savings `Q^{-c₄}` and `Y^{-c}` of the local representations become a power saving `Z^{-κ}`
  at the scale `Z` (`cfcmS_numI`, `cfcmS_numII`);
* Type I: from the Type I statement of c:arithmetic-sampling for window systems
  (`cfcmS_typeI`, in the form `hI`) and the centred local saving (`cfcmp_box_of_rep`, in the
  form `hB`), the Type I box sums of the halved summand at the scale `Z` are
  `≤ C_b (Z/m) Z^{-κ}` (`cfcmS_branchI`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

section Num

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem cfcmS_card_C (hfin : (caps β).Finite) (i₀ m' n : ℕ) (h : i₀ + m' + 2 ≤ n) :
    (Fintype.card (CFCmSCPath Q hfin i₀ m') : ℝ) ≤
      Fintype.card Q * (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n := by
  simp only [CFCmSCPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  push_cast
  set T : ℝ := ((cfcmpTriples (Q := Q) hfin).card : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have h1 : T * (T ^ i₀ * (T * (T ^ m' * (Fintype.card Q : ℝ)))) =
      (Fintype.card Q : ℝ) * T ^ (i₀ + m' + 2) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc T ^ (i₀ + m' + 2) ≤ (T + 1) ^ (i₀ + m' + 2) := pow_le_pow_left₀ hT (by linarith) _
    _ ≤ (T + 1) ^ n := pow_le_pow_right₀ (by linarith) h

theorem cfcmS_card_O (hfin : (caps β).Finite) (n₀ n : ℕ) (h : n₀ + 1 ≤ n) :
    (Fintype.card (CFCmSOPath Q hfin n₀) : ℝ) ≤
      Fintype.card Q * (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n := by
  simp only [CFCmSOPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  push_cast
  set T : ℝ := ((cfcmpTriples (Q := Q) hfin).card : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have h1 : T * (T ^ n₀ * (Fintype.card Q : ℝ)) = (Fintype.card Q : ℝ) * T ^ (n₀ + 1) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc T ^ (n₀ + 1) ≤ (T + 1) ^ (n₀ + 1) := pow_le_pow_left₀ hT (by linarith) _
    _ ≤ (T + 1) ^ n := pow_le_pow_right₀ (by linarith) h

/-- The polynomial grows like its leading term: `k₀ x^s ≤ P(x)` for `x ≥ x₁`. -/
theorem cfcmS_poly_low (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ x1 k0 : ℝ, 1 ≤ x1 ∧ 0 < k0 ∧ ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x := by
  obtain ⟨x1, k0, k1, k2, k3, hx1, hk0, -, -, -, -, hb, -⟩ := cterm_PR_deriv P hP1 hlead
  refine ⟨x1, k0, hx1, hk0, fun x hx => ?_⟩
  rw [← csmp4_eval_eq]
  exact (hb x hx).1

theorem cfcmS_low_aux {c k0 X x p b B δ : ℝ} {s : ℕ} (hc : 0 < c) (hk0 : 0 < k0) (hX : 1 ≤ X)
    (hxX : X ≤ x) (hpoly : k0 * x ^ s ≤ p) (hb : 0 ≤ b) (hB : B ≤ X ^ ((s : ℝ) - δ))
    (hδ : c / k0 ≤ X ^ δ) : B ≤ (p + b) / c := by
  have hX0 : 0 < X := by linarith
  have hXd : 0 < X ^ δ := Real.rpow_pos_of_pos hX0 δ
  have hXs : 0 < X ^ s := pow_pos hX0 s
  have h1 : X ^ ((s : ℝ) - δ) = X ^ s / X ^ δ := by rw [Real.rpow_sub hX0, Real.rpow_natCast]
  have hck : c ≤ X ^ δ * k0 := (div_le_iff₀ hk0).1 hδ
  have h2 : X ^ s / X ^ δ ≤ k0 * X ^ s / c := by
    rw [div_le_div_iff₀ hXd hc]
    nlinarith
  have h3 : k0 * X ^ s ≤ k0 * x ^ s :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hxX s) hk0.le
  have h4 : B ≤ k0 * X ^ s / c := hB.trans (h1 ▸ h2)
  rw [le_div_iff₀ hc] at h4 ⊢
  linarith

theorem cfcmS_Q_le {N Q ε c₄ : ℝ} (hβ : 1 < β) (hN : 0 < N)
    (hNQ : N ^ ε ≤ β * Q) (hc₄ : 0 ≤ c₄) : Q ^ (-c₄) ≤ β ^ c₄ * N ^ (-(ε * c₄)) := by
  have hβ0 : 0 < β := by linarith
  have h1 : N ^ ε / β ≤ Q := by rw [div_le_iff₀ hβ0]; linarith
  have h2 : 0 < N ^ ε / β := by positivity
  calc Q ^ (-c₄) ≤ (N ^ ε / β) ^ (-c₄) := Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
    _ = β ^ c₄ * N ^ (-(ε * c₄)) := by
      rw [Real.div_rpow (by positivity) hβ0.le, ← Real.rpow_mul hN.le, Real.rpow_neg hβ0.le,
        div_inv_eq_mul, mul_comm]
      congr 2
      ring

/-- Type I: the box saving at the scale `Z` (with `Y ≥ Z^{1/2}`). -/
theorem cfcmS_numI {Z Y N Q ε ζ C c₄ Cerr cerr a κ Pc Pm S : ℝ} (hβ : 1 < β) (hZ1 : 1 ≤ Z)
    (hY1 : 1 ≤ Y) (hYZ : Z ^ (1 / 2 : ℝ) ≤ Y) (hN : N = Y ^ ζ)
    (hNQ : N ^ ε ≤ β * Q) (hc₄ : 0 ≤ c₄) (hCerr : 0 ≤ Cerr) (ha0 : 0 ≤ a) (ha1 : a ≤ ζ * (ε * c₄))
    (ha2 : a ≤ cerr) (hκ : κ ≤ a / 2) (hPc0 : 0 ≤ Pc) (hPc : Pc ≤ Pm)
    (hS : S ≤ Y * (Pc * (max C 0 * Q ^ (-c₄)) + Pc * (Cerr * Y ^ (-cerr)))) :
    S ≤ Pm * (max C 0 * β ^ c₄ + Cerr) * Y * Z ^ (-κ) := by
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hQ := cfcmS_Q_le hβ hN0 hNQ hc₄
  have hNY : N ^ (-(ε * c₄)) = Y ^ (-(ζ * (ε * c₄))) := by
    rw [hN, ← Real.rpow_mul hY0.le]; ring_nf
  have hmC : 0 ≤ max C 0 := le_max_right _ _
  have hβc : 0 ≤ β ^ c₄ := by positivity
  have e1 : Q ^ (-c₄) ≤ β ^ c₄ * Y ^ (-a) :=
    hQ.trans (by rw [hNY]; exact mul_le_mul_of_nonneg_left (csmp4_rpow_le_rpow_neg hY1 ha1) hβc)
  have e2 : Y ^ (-cerr) ≤ Y ^ (-a) := csmp4_rpow_le_rpow_neg hY1 ha2
  have e3 : Y ^ (-a) ≤ Z ^ (-κ) := by
    calc Y ^ (-a) ≤ (Z ^ (1 / 2 : ℝ)) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hYZ (by linarith)
      _ = Z ^ (-(a / 2)) := by rw [← Real.rpow_mul (by linarith)]; ring_nf
      _ ≤ Z ^ (-κ) := csmp4_rpow_le_rpow_neg hZ1 hκ
  have h1 : max C 0 * Q ^ (-c₄) + Cerr * Y ^ (-cerr) ≤ (max C 0 * β ^ c₄ + Cerr) * Z ^ (-κ) := by
    have i1 := mul_le_mul_of_nonneg_left e1 hmC
    have i2 := mul_le_mul_of_nonneg_left e2 hCerr
    have i3 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ max C 0 * β ^ c₄ + Cerr)
    nlinarith
  have h3 : 0 ≤ (max C 0 * β ^ c₄ + Cerr) * Z ^ (-κ) := by positivity
  calc S ≤ Y * Pc * (max C 0 * Q ^ (-c₄) + Cerr * Y ^ (-cerr)) := by
        have : Y * (Pc * (max C 0 * Q ^ (-c₄)) + Pc * (Cerr * Y ^ (-cerr))) =
          Y * Pc * (max C 0 * Q ^ (-c₄) + Cerr * Y ^ (-cerr)) := by ring
        linarith
    _ ≤ Y * Pc * ((max C 0 * β ^ c₄ + Cerr) * Z ^ (-κ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ Y * Pm * ((max C 0 * β ^ c₄ + Cerr) * Z ^ (-κ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPc hY0.le) h3
    _ = Pm * (max C 0 * β ^ c₄ + Cerr) * Y * Z ^ (-κ) := by ring

/-- Type II: the averaged pair saving at the scale `Z` (with `Y > Z^b / 2`). -/
theorem cfcmS_numII {Z Y N Q ε ζ C c₄ Cerr cerr a κ Pc Pm M2 nb Se S bexp : ℝ} (hβ : 1 < β)
    (hZ1 : 1 ≤ Z) (hY1 : 1 ≤ Y) (hYZ : Z ^ bexp / 2 < Y) (hN : N = Y ^ ζ)
    (hNQ : N ^ ε ≤ β * Q) (hc₄ : 0 ≤ c₄) (hCerr : 0 ≤ Cerr) (ha0 : 0 ≤ a)
    (ha1 : a ≤ ζ * (ε * c₄)) (ha2 : a ≤ cerr) (hκ : κ ≤ bexp * a) (hPc0 : 0 ≤ Pc)
    (hPc : Pc ≤ Pm) (hM2 : 0 ≤ M2) (hnb : nb ≤ Cerr * M2 * Y ^ (-cerr))
    (hSe : Se ≤ Cerr * M2 * Y ^ (-cerr))
    (hS : S ≤ Y * nb + M2 * (Y * (Pc * (max C 0 * Q ^ (-c₄)))) + Y * (Pc * Se)) :
    S ≤ (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ a * M2 * Y * Z ^ (-κ) := by
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hQ := cfcmS_Q_le hβ hN0 hNQ hc₄
  have hNY : N ^ (-(ε * c₄)) = Y ^ (-(ζ * (ε * c₄))) := by
    rw [hN, ← Real.rpow_mul hY0.le]; ring_nf
  have hmC : 0 ≤ max C 0 := le_max_right _ _
  have hβc : 0 ≤ β ^ c₄ := by positivity
  have e1 : Q ^ (-c₄) ≤ β ^ c₄ * Y ^ (-a) :=
    hQ.trans (by rw [hNY]; exact mul_le_mul_of_nonneg_left (csmp4_rpow_le_rpow_neg hY1 ha1) hβc)
  have e2 : Y ^ (-cerr) ≤ Y ^ (-a) := csmp4_rpow_le_rpow_neg hY1 ha2
  have hZb : 0 < Z ^ bexp / 2 := by have : 0 < Z ^ bexp := by positivity
                                    linarith
  have e3 : Y ^ (-a) ≤ 2 ^ a * Z ^ (-κ) := by
    calc Y ^ (-a) ≤ (Z ^ bexp / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos hZb hYZ.le (by linarith)
      _ = 2 ^ a * Z ^ (-(bexp * a)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        congr 2
        ring
      _ ≤ 2 ^ a * Z ^ (-κ) :=
        mul_le_mul_of_nonneg_left (csmp4_rpow_le_rpow_neg hZ1 hκ) (by positivity)
  have hYa : 0 ≤ Y ^ (-a) := by positivity
  have hYc : 0 ≤ Y ^ (-cerr) := by positivity
  have hS2 : S ≤ M2 * Y * ((Cerr + Pc * (max C 0 * β ^ c₄ + Cerr)) * Y ^ (-a)) := by
    have i1 : Y * nb ≤ Y * (Cerr * M2 * Y ^ (-a)) :=
      mul_le_mul_of_nonneg_left (hnb.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) hY0.le
    have i2 : max C 0 * Q ^ (-c₄) ≤ max C 0 * (β ^ c₄ * Y ^ (-a)) :=
      mul_le_mul_of_nonneg_left e1 hmC
    have i3 : M2 * (Y * (Pc * (max C 0 * Q ^ (-c₄)))) ≤
        M2 * (Y * (Pc * (max C 0 * (β ^ c₄ * Y ^ (-a))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left i2 hPc0) hY0.le) hM2
    have i4 : Y * (Pc * Se) ≤ Y * (Pc * (Cerr * M2 * Y ^ (-a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hSe.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) hPc0) hY0.le
    have : M2 * Y * ((Cerr + Pc * (max C 0 * β ^ c₄ + Cerr)) * Y ^ (-a)) =
        Y * (Cerr * M2 * Y ^ (-a)) + M2 * (Y * (Pc * (max C 0 * (β ^ c₄ * Y ^ (-a))))) +
          Y * (Pc * (Cerr * M2 * Y ^ (-a))) := by ring
    linarith
  have hK0 : 0 ≤ Cerr + Pc * (max C 0 * β ^ c₄ + Cerr) := by positivity
  have hK1 : Cerr + Pc * (max C 0 * β ^ c₄ + Cerr) ≤ Cerr + Pm * (max C 0 * β ^ c₄ + Cerr) := by
    have := mul_le_mul_of_nonneg_right hPc (by positivity : 0 ≤ max C 0 * β ^ c₄ + Cerr)
    linarith
  calc S ≤ M2 * Y * ((Cerr + Pc * (max C 0 * β ^ c₄ + Cerr)) * Y ^ (-a)) := hS2
    _ ≤ M2 * Y * ((Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * (2 ^ a * Z ^ (-κ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hK1 e3 hYa (hK0.trans hK1)
    _ = (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ a * M2 * Y * Z ^ (-κ) := by ring

end Num

section BranchI

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

omit [Fact (IsIntegral ℤ β)] in
/-- `N^ε ≤ β Q` for `Q = β^{⌊ε log_β N⌋}`. -/
theorem cfcmS_NQ (hβ : 1 < β) {ε N : ℝ} (hN : 0 < N) : N ^ ε ≤ β * csampQ β ε N := by
  have hβ0 : 0 < β := by linarith
  have h1 : N ^ ε = β ^ (Real.logb β N * ε) := by
    rw [Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hN]
  have h2 : Real.logb β N * ε ≤ ((csampW β ε N + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (ε * Real.logb β N)
    unfold csampW
    push_cast
    linarith
  rw [h1]
  calc β ^ (Real.logb β N * ε) ≤ β ^ (((csampW β ε N + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hβ.le h2
    _ = β * csampQ β ε N := by rw [Real.rpow_natCast, pow_succ, mul_comm]; rfl

/-- Paper: proof of c:finite-state-comparison, the Type I box bound at the scale `Z`. -/
theorem cfcmS_branchI (hP : IsPisot β) (hA1 : 1 ≤ csampA1 β) (c : Fld β) (hc : 0 < (c : ℝ))
    (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (k : ℕ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ : ℕ) (sh : CSampLocalShape β) (hng : sh.ng = 1)
    (hnS : sh.nS = 1) (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0)
    {ε ζ₁ bexp X₀ C c₄ N₀ Cerr cerr x1 k0 ζb Pm Cb κ : ℝ} (n₁ : ℕ) (hζ₁ : 0 < ζ₁)
    (hε : 0 < ε) (hb4 : bexp ≤ 1 / 4) (hc₄ : 0 < c₄) (hCerr : 0 ≤ Cerr) (hcerr : 0 < cerr)
    (hk0 : 0 < k0)
    (hI : ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m),
      ∃ Jt : ℕ, CFCmSWin sh ε ((X / m) ^ ζ₁) Jt ∧
        β ^ ((Jt + 1) * csampW β ε ((X / m) ^ ζ₁)) ≤ X ^ ((P.natDegree : ℝ) - 1 / 100) ∧
        ∀ Sy : CFCmSSys sh, Sy.Bounded →
          Sy.TermOK (c : ℝ) (cfcmSV P b (fun _ => (m : ℝ)) en) (X / m)
            (Jt * csampW β ε ((X / m) ^ ζ₁)) →
          CFCmpLocalRep c sh ε ((X / m) ^ ζ₁) k Sy.Fl (X / m)
            (fun y => cfcmSAct c ε ((X / m) ^ ζ₁) Sy Q₀ (fun _ => (m : ℝ))
              (cfcmSV P b (fun _ => (m : ℝ)) en) Jt (y : ℝ))
            J.indices (Cerr * (X / m) ^ (-cerr)))
    (hB : ∀ N : ℝ, N₀ ≤ N → ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
      ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        CFCmpLocalRep c sh ε N k
          (fun i j => cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err))
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hn₁ : sh.Lstar * (2 / ε) + 2 ≤ n₁)
    (hPm : (Fintype.card Q : ℝ) * (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n₁ ≤ Pm)
    (hζb : ζb ≤ ε * ζ₁ / 4) (hκ : κ ≤ min (ζ₁ * (ε * c₄)) cerr / 2)
    (hCb : Pm * (max C 0 * β ^ c₄ + Cerr) ≤ Cb)
    (Z : ℝ) (hZX : X₀ ≤ Z) (hZ1 : 1 ≤ Z) (hZx : x1 ≤ Z) (hZc : (c : ℝ) / k0 ≤ Z ^ (1 / 100 : ℝ))
    (hZN : N₀ ≤ Z ^ (ζ₁ / 2)) (L : ℕ) (hL : (L : ℝ) ≤ ζb * Real.logb β Z) (b : ℕ)
    (R : CFCmpRule nτ Q) (hR : R.Bounded) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (m : ℕ) (hm : 1 ≤ m) (hmZ : (m : ℝ) ≤ Z ^ (2 * bexp)) (J : SummationInterval (Z / m)) :
    ‖∑ y ∈ J.indices, (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m * y)‖ ≤
      Cb * (Z / m) * Z ^ (-κ) := by
  have hβ := hP.2.1
  obtain ⟨Jt, hwin, hJt1, hrep⟩ := hI Z hZX (fun _ => b) Q₀ hQ₀ m hm hmZ J
  obtain ⟨-, hW1, hWlo, ⟨r₀, hAr, hrH, hK⟩, hHJ, hJU, hJtc⟩ := hwin
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ0 : 0 < Z := by linarith
  have hYZ : Z ^ (1 / 2 : ℝ) ≤ Z / m := by
    rw [le_div_iff₀ hm0]
    have h1 : (m : ℝ) ≤ Z ^ (1 / 2 : ℝ) :=
      hmZ.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith))
    have h2 : Z ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ) = Z := by
      rw [← Real.rpow_add hZ0]; norm_num
    nlinarith [Real.rpow_nonneg hZ0.le (1 / 2 : ℝ)]
  have hY1 : 1 ≤ Z / m := (Real.one_le_rpow hZ1 (by norm_num)).trans hYZ
  have hY0 : 0 < Z / m := by linarith
  set N := (Z / m) ^ ζ₁ with hNdef
  have hNZ : Z ^ (ζ₁ / 2) ≤ N := by
    calc Z ^ (ζ₁ / 2) = (Z ^ (1 / 2 : ℝ)) ^ ζ₁ := by rw [← Real.rpow_mul hZ0.le]; ring_nf
      _ ≤ N := Real.rpow_le_rpow (by positivity) hYZ hζ₁.le
  have hN₀ : N₀ ≤ N := hZN.trans hNZ
  have hN0 : 0 < N := by positivity
  have hLA : L ≤ csampA1 β * csampW β ε N := by
    have hlogN : Real.logb β N = ζ₁ * Real.logb β (Z / m) := Real.logb_rpow_eq_mul_logb_of_pos hY0
    have hlogY : Real.logb β Z / 2 ≤ Real.logb β (Z / m) := by
      have := Real.logb_le_logb_of_le hβ (by positivity) hYZ
      rw [Real.logb_rpow_eq_mul_logb_of_pos hZ0] at this
      linarith
    have hlZ : 0 ≤ Real.logb β Z := Real.logb_nonneg hβ hZ1
    have i1 : ζb * Real.logb β Z ≤ ε * ζ₁ / 4 * Real.logb β Z :=
      mul_le_mul_of_nonneg_right hζb hlZ
    have i2 : ε * ζ₁ / 4 * Real.logb β Z ≤ ε * ζ₁ / 2 * Real.logb β (Z / m) := by
      have := mul_le_mul_of_nonneg_left hlogY (by positivity : 0 ≤ ε * ζ₁ / 2)
      linarith
    have hLW : (L : ℝ) ≤ csampW β ε N := by
      have : ε * Real.logb β N / 2 = ε * ζ₁ / 2 * Real.logb β (Z / m) := by rw [hlogN]; ring
      linarith
    have hLW' : L ≤ csampW β ε N := by exact_mod_cast hLW
    calc L ≤ csampW β ε N := hLW'
      _ ≤ csampA1 β * csampW β ε N := Nat.le_mul_of_pos_left _ hA1
  have hlow : ∀ i j (z : ℤ), Z / m ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ) / (c : ℝ) := by
    intro i j z hz
    simp only [cfcmSV, hen, Nat.cast_zero, add_zero]
    have hmz : Z ≤ (m : ℝ) * z := by
      rw [div_le_iff₀ hm0] at hz
      linarith
    refine cfcmS_low_aux hc hk0 hZ1 hmz (hx1 _ (hZx.trans hmz)) (Nat.cast_nonneg b) ?_ hZc
    refine (pow_le_pow_right₀ hβ.le ?_).trans hJt1
    exact Nat.mul_le_mul_right _ (Nat.le_succ Jt)
  have hQpos : 0 < csampQ β ε N := pow_pos (by linarith) _
  have hJt1' : Jt + 1 ≤ n₁ := by
    have : (Jt : ℝ) + 1 ≤ n₁ := by linarith
    exact_mod_cast this
  have hcard : (Fintype.card (CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) : ℝ) ≤ Pm :=
    (cfcmS_card_C hfin _ _ n₁ (by omega)).trans hPm
  have hpaths := cfcmS_boxI_paths hP c Fr hfin sh hng hnS ε N R hR τ D₁ L P hPI b Q₀ m en hen
    r₀ Jt hW1 hAr hrH hK hHJ hJU hLA k (Y := Z / m) (A := max C 0 * csampQ β ε N ^ (-c₄))
    (err := Cerr * (Z / m) ^ (-cerr)) hY0 (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQpos.le _)) (by positivity) J.indices
    (fun y hy => J.lower y hy) hlow hrep (fun F hF hok E₀ hE₀ hc' G hG =>
      (hB N hN₀ L hLA F hF hok E₀ hE₀ hc' (Z / m) G J.indices _ hY0 hG).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)) _) hY0.le))
  have hnum := cfcmS_numI (a := min (ζ₁ * (ε * c₄)) cerr) hβ hZ1 hY1 hYZ hNdef
    (cfcmS_NQ hβ hN0) hc₄.le hCerr (le_min (mul_pos hζ₁ (mul_pos hε hc₄)).le hcerr.le) (min_le_left _ _) (min_le_right _ _) hκ
    (Nat.cast_nonneg _) hcard hpaths
  calc _ ≤ Pm * (max C 0 * β ^ c₄ + Cerr) * (Z / m) * Z ^ (-κ) := hnum
    _ ≤ Cb * (Z / m) * Z ^ (-κ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hY0.le) (by positivity)

end BranchI

end GelfondSarnak.PisotNumeration
