import GelfondSarnak.PisotNumeration.CXFtuGood
import GelfondSarnak.PisotNumeration.CXFtuNegHyp
import GelfondSarnak.PisotNumeration.CFOrbInterval

/-!
# The double table on the common torus

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
the double table `𝒯(V, δ)(y) = |S|⁻¹ ∑_q 𝒯_+^q(V)(D₋y) · 𝒩_q(δ)(D₊y)` on the common torus point
`y = p_R(v/(D₊D₋))` (the torus points of the two frames are `x_± = D_∓ y`,
`cxfts_cTermPt_mul`):

* `cxftu_tbl_norm_le`, `cxftu_tbl_add_int`: bounded by one, periodic modulo `ℤ^d`;
* `cxftu_tbl_eq_proj`: on the joint success set it is `|S|⁻¹ ā(v)` (`cxftu_proj_eq`);
* `cxftu_tbl_piecewise`: along the common torus of denominator `C_β D₊D₋ N_β^R` it is constant
  off the dilated hyperplanes of the two factors (`cxfts_torusPt_mul`,
  `cxfts_piecewise_scale`, products and sums).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:full-automata. The double table at the common torus point `y`. -/
def cxftuTbl (FrP FrN : PisotFrame (lowFirst M) β) (B : CTermBox β) (t₀ : ℝ) (s : ℕ)
    (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls W₁ : ℕ) (δ : FrN.FQ × FrN.V0 × ℝ)
    (V : Finset (S → S)) (y : Fin (dimP β) → ℝ) : ℂ :=
  ((Fintype.card S : ℂ))⁻¹ * ∑ q : S,
    (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M).table (cxftsCyl M q) V W₁ w
        (fun k => (FrN.D0 (Nat.succ_pos _) : ℝ) * y k) *
      cxftuNegTab (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) rad o A₄ w cls δ q
        (fun k => (FrP.D0 (Nat.succ_pos _) : ℝ) * y k)

theorem cxftu_cyl_norm_le (q : S) (lw : Fin 1 → List (Dig β)) (T : S → S) :
    ‖cxftsCyl M q lw T‖ ≤ 1 := by
  unfold cxftsCyl cylTable cxftsInd
  simp only
  split_ifs <;> simp

theorem cxftu_tbl_norm_le (FrP FrN : PisotFrame (lowFirst M) β) (B : CTermBox β) (t₀ : ℝ)
    (s : ℕ) (rad : S → S) (o : S → ℝ → ℂ) (ho : ∀ s x, ‖o s x‖ ≤ 1) (A₄ w cls W₁ : ℕ)
    (δ : FrN.FQ × FrN.V0 × ℝ) (V : Finset (S → S)) (y : Fin (dimP β) → ℝ) :
    ‖cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ δ V y‖ ≤ 1 := by
  unfold cxftuTbl
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h | h
  · rw [h]; simp
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast h
  rw [inv_mul_le_iff₀ hS, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q : S, (1 : ℝ) := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_one₀ (cfOrb_table_norm_le (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M)
            (cxftsCyl M q) (cxftu_cyl_norm_le q) V W₁ w _) (norm_nonneg _)
          (cxftu_norm_negTab_le (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) rad o ho A₄ w cls δ q _)
    _ = _ := by simp

theorem cxftu_tbl_add_int (hW : WeakFiniteness) (hP : IsPisot β) (FrP FrN : PisotFrame (lowFirst M) β)
    (B : CTermBox β) {t₀ : ℝ} (ht : t₀ ∈ ZInv β) (s : ℕ) (rad : S → S) (o : S → ℝ → ℂ)
    (A₄ w cls W₁ : ℕ) (δ : FrN.FQ × FrN.V0 × ℝ) (V : Finset (S → S))
    (y : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ δ V (y + fun k => (z k : ℝ)) =
      cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ δ V y := by
  unfold cxftuTbl
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : (fun k => (FrN.D0 (Nat.succ_pos _) : ℝ) * (y + fun k => (z k : ℝ)) k) =
      (fun k => (FrN.D0 (Nat.succ_pos _) : ℝ) * y k) +
        fun k => (((FrN.D0 (Nat.succ_pos _) : ℤ) * z k : ℤ) : ℝ) := by
    funext k; simp only [Pi.add_apply]; push_cast; ring
  have e2 : (fun k => (FrP.D0 (Nat.succ_pos _) : ℝ) * (y + fun k => (z k : ℝ)) k) =
      (fun k => (FrP.D0 (Nat.succ_pos _) : ℝ) * y k) +
        fun k => (((FrP.D0 (Nat.succ_pos _) : ℤ) * z k : ℤ) : ℝ) := by
    funext k; simp only [Pi.add_apply]; push_cast; ring
  rw [e1, e2, CTermSetup.cfOrb_table_add_int (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M) hW hP ht,
    cxftu_negTab_add hW hP (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) ht rad o A₄ w cls δ q]

/-- Paper: c:full-automata (finite data): on the joint success set the double table at the
common torus point is `|S|⁻¹ ā(v)`. -/
theorem cxftu_tbl_eq_proj (FrP FrN : PisotFrame (lowFirst M) β) (B : CTermBox β) (t₀ : ℝ)
    (s : ℕ) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls W₁ K : ℕ) (v : ℕ)
    (h : cxftbProj FrP FrN rad o v =
      ∑ q : S, (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M).table (cxftsCyl M q)
          (cTermImage FrP s w W₁ ((v : ℝ) / 1)) W₁ w
          (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ)) *
        cxftuNegTab (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) rad o A₄ w cls
          (cxftuDeep FrN K w (ccharRemNeg β (v : ℝ) K)) q
          (cTermPt β 1 (FrN.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ))) :
    ((Fintype.card S : ℂ))⁻¹ * cxftbProj FrP FrN rad o v =
      cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ (cxftuDeep FrN K w (ccharRemNeg β (v : ℝ) K))
        (cTermImage FrP s w W₁ ((v : ℝ) / 1))
        (cTermPt β 1 (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _)) (cTermR β s w)
          (v : ℝ)) := by
  rw [h]
  unfold cxftuTbl
  congr 1
  have e1 := cxfts_cTermPt_mul (β := β) 1 (FrP.D0 (Nat.succ_pos _)) (FrN.D0 (Nat.succ_pos _))
    (cTermR β s w) (FrN.D0_pos _) (v : ℝ)
  have e2 := cxfts_cTermPt_mul (β := β) 1 (FrN.D0 (Nat.succ_pos _)) (FrP.D0 (Nat.succ_pos _))
    (cTermR β s w) (FrP.D0_pos _) (v : ℝ)
  rw [mul_comm (FrN.D0 (Nat.succ_pos _)) (FrP.D0 (Nat.succ_pos _))] at e2
  rw [e1, e2]

/-- The common torus point moves by an integer vector under integral translations of the
parameter. -/
theorem cxftu_torusPt_add_int {s : ℕ} (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (M' : ℕ) (vu vj : ℤ) (A : Fin s → ℤ)
    (t : Fin s × Fin (dimP β - 1) → ℝ) (z : Fin s × Fin (dimP β - 1) → ℤ) :
    cTermTorusPt a U M' vu vj A (t + fun i => (z i : ℝ)) =
      cTermTorusPt a U M' vu vj A t +
        fun k => ((∑ lp : Fin s × Fin (dimP β - 1), U k lp.2 * A lp.1 * z lp : ℤ) : ℝ) := by
  funext k
  unfold cTermTorusPt
  simp only [Pi.add_apply]
  push_cast
  rw [show ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * (t lp + (z lp : ℝ)) =
      ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * t lp +
        ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * (z lp : ℝ) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun lp _ => by ring]
  ring

/-- The representation of `c:ray-tori` at `D₁D₂` is a representation at `D₁` with the
denominator `C D₁ N^R`. -/
theorem cxftu_rep_mul {Cβc D₁ D₂ R : ℕ} (hD₂ : 0 < D₂) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / 1) / (((D₁ * D₂ : ℕ) : ℝ) * β ^ R))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) /
        (Cβc * (D₁ * D₂) * cTermNβ β ^ R : ℕ)) :
    ∀ k, physPoint β (-((1 / 1) / ((D₁ : ℝ) * β ^ R))) k =
      ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D₁ * cTermNβ β ^ R : ℕ) := by
  intro k
  have h1 := congrFun (cxfts_cTermPt_mul (β := β) 1 D₁ D₂ R hD₂ 1) k
  unfold cTermPt at h1
  rw [h1, hrep k]
  have hD : (D₂ : ℝ) ≠ 0 := by exact_mod_cast hD₂.ne'
  push_cast
  field_simp

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:full-automata (quantitative evaluation), with c:ray-tori for both frames: the
double table along the common torus of denominator `C D₊D₋N^R` is constant off the dilated
hyperplanes of its factors. -/
theorem cxftu_tbl_piecewise (hW : WeakFiniteness) (hP : IsPisot β)
    (FrP FrN : PisotFrame (lowFirst M) β) (B : CTermBox β) {t₀ : ℝ} (ht : t₀ ∈ ZInv β) (s : ℕ)
    (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls W₁ : ℕ) (δ : FrN.FQ × FrN.V0 × ℝ)
    (V : Finset (S → S)) {Cβc R : ℕ} (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (vu vj : ℤ) (A : Fin s → ℤ) {NP NN : ℝ}
    (hpP : ∀ q : S, CTermPiecewise (fun θ => (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M).table
      (cxftsCyl M q) V W₁ w (cTermTorusPt a U (Cβc * FrP.D0 (Nat.succ_pos _) * cTermNβ β ^ R)
        vu vj A θ)) NP)
    (hpN : ∀ q : S, CTermPiecewise (fun θ => cxftuNegTab (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M)
      rad o A₄ w cls δ q (cTermTorusPt a U (Cβc * FrN.D0 (Nat.succ_pos _) * cTermNβ β ^ R)
        vu vj A θ)) NN) :
    CTermPiecewise (fun θ => cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ δ V
        (cTermTorusPt a U (Cβc * (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _)) *
          cTermNβ β ^ R) vu vj A θ))
      (Fintype.card S * ((NP * (FrN.D0 (Nat.succ_pos _) : ℝ) ^
          Fintype.card (Fin s × Fin (dimP β - 1)) +
          Fintype.card (Fin s × Fin (dimP β - 1)) * (FrN.D0 (Nat.succ_pos _) : ℝ)) +
        (NN * (FrP.D0 (Nat.succ_pos _) : ℝ) ^ Fintype.card (Fin s × Fin (dimP β - 1)) +
          Fintype.card (Fin s × Fin (dimP β - 1)) * (FrP.D0 (Nat.succ_pos _) : ℝ)))) := by
  set DP := FrP.D0 (Nat.succ_pos _) with hDP
  set DN := FrN.D0 (Nat.succ_pos _) with hDN
  have hDP0 : 0 < DP := FrP.D0_pos _
  have hDN0 : 0 < DN := FrN.D0_pos _
  set StP : CTermSetup β M := ⟨FrP, B, t₀, 1, s, 1⟩ with hStP
  set StN : CTermSetup β M := ⟨FrN, B, t₀, 1, s, 1⟩ with hStN
  set fP : S → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun q θ => StP.table (cxftsCyl M q) V W₁ w
    (cTermTorusPt a U (Cβc * DP * cTermNβ β ^ R) vu vj A θ) with hfP
  set fN : S → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ := fun q θ => cxftuNegTab StN rad o A₄ w cls
    δ q (cTermTorusPt a U (Cβc * DN * cTermNβ β ^ R) vu vj A θ) with hfN
  have hX1 : ∀ θ, (fun k => (DN : ℝ) * cTermTorusPt a U (Cβc * (DP * DN) * cTermNβ β ^ R)
      vu vj A θ k) = cTermTorusPt a U (Cβc * DP * cTermNβ β ^ R) vu vj A
        (fun lp => (DN : ℝ) * θ lp) := by
    intro θ
    rw [show Cβc * (DP * DN) * cTermNβ β ^ R = (Cβc * DP * cTermNβ β ^ R) * DN by ring]
    exact cxfts_torusPt_mul a U _ DN hDN0 vu vj A θ
  have hX2 : ∀ θ, (fun k => (DP : ℝ) * cTermTorusPt a U (Cβc * (DP * DN) * cTermNβ β ^ R)
      vu vj A θ k) = cTermTorusPt a U (Cβc * DN * cTermNβ β ^ R) vu vj A
        (fun lp => (DP : ℝ) * θ lp) := by
    intro θ
    rw [show Cβc * (DP * DN) * cTermNβ β ^ R = (Cβc * DN * cTermNβ β ^ R) * DP by ring]
    exact cxfts_torusPt_mul a U _ DP hDP0 vu vj A θ
  have key : (fun θ => cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ δ V
      (cTermTorusPt a U (Cβc * (DP * DN) * cTermNβ β ^ R) vu vj A θ)) =
      fun θ => ((Fintype.card S : ℂ))⁻¹ * ∑ q ∈ (Finset.univ : Finset S),
        fP q (fun lp => (DN : ℝ) * θ lp) * fN q (fun lp => (DP : ℝ) * θ lp) := by
    funext θ
    unfold cxftuTbl
    rw [hX1 θ, hX2 θ]
  have hperP : ∀ q (θ : Fin s × Fin (dimP β - 1) → ℝ) (z : Fin s × Fin (dimP β - 1) → ℤ),
      fP q (θ + fun i => (z i : ℝ)) = fP q θ := by
    intro q θ z
    simp only [hfP]
    rw [cxftu_torusPt_add_int, CTermSetup.cfOrb_table_add_int StP hW hP ht]
  have hperN : ∀ q (θ : Fin s × Fin (dimP β - 1) → ℝ) (z : Fin s × Fin (dimP β - 1) → ℤ),
      fN q (θ + fun i => (z i : ℝ)) = fN q θ := by
    intro q θ z
    simp only [hfN]
    rw [cxftu_torusPt_add_int, cxftu_negTab_add hW hP StN ht]
  have hq : ∀ q ∈ (Finset.univ : Finset S), CTermPiecewise
      (fun θ => fP q (fun lp => (DN : ℝ) * θ lp) * fN q (fun lp => (DP : ℝ) * θ lp))
      ((NP * (DN : ℝ) ^ Fintype.card (Fin s × Fin (dimP β - 1)) +
          Fintype.card (Fin s × Fin (dimP β - 1)) * (DN : ℝ)) +
        (NN * (DP : ℝ) ^ Fintype.card (Fin s × Fin (dimP β - 1)) +
          Fintype.card (Fin s × Fin (dimP β - 1)) * (DP : ℝ))) := fun q _ =>
    cxfts_piecewise_mul (cxfts_piecewise_scale (fP q) (hperP q) (hpP q) hDN0)
      (cxfts_piecewise_scale (fN q) (hperN q) (hpN q) hDP0)
  have h := cxfts_piecewise_smul (cxfts_piecewise_sum Finset.univ hq) ((Fintype.card S : ℂ))⁻¹
  rw [Finset.card_univ] at h
  rw [key]
  exact h

end GelfondSarnak.PisotNumeration
