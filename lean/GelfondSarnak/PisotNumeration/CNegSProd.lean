import GelfondSarnak.PisotNumeration.CNegSCopy
import GelfondSarnak.PisotNumeration.CNegSCore
import GelfondSarnak.PisotNumeration.CNegLocTree

/-!
# Case (B) sampling: the grid version of the summand and its factorization

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the summand
`∏_i e(±(Q_0(m_i y) + ∑_j θ_j z_λ(R_ij(y))))` is, on good grid cells, the product of the twist,
the lower values of case (B) (positive and negative discarded windows, central block), the grid
readings at the positive upper labels, the grid readings and the deep reading at the negative
upper labels, and the terminal digit characters.

* `cnegSFup`, `cnegSF`: the upper grid functions of case (B) (the frozen index of a copy is
  `cnegSIdx` of its argument at the base point `y`);
* `cnegSGt`: the grid version `G̃` (each copy uses the frozen index of its own argument);
* `cnegS_Gt_factor`: on translates `y + w` with unchanged terminal words and frozen indices,
  `G̃(y + w)` is the terminal constant times the integrand of the original mean of case (B);
* `cnegS_Gt_eq_act`: on good grid cells, `G̃` is the actual summand `cnegSAct`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cnegS_lower_bounded (ϑ : ℝ) : (cnegLower ϑ).Bounded :=
  ⟨fun _ _ => by show ‖eR _‖ ≤ 1; rw [eR_eq_e, norm_e],
    fun _ _ => by show ‖eR _‖ ≤ 1; rw [eR_eq_e, norm_e],
    fun _ => by show ‖eR _‖ ≤ 1; rw [eR_eq_e, norm_e]⟩

/-- The upper grid functions of one copy in case (B), with frozen index `I`. -/
def cnegSFup (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ) :
    Fin (clocUpperCount sh ε N) ⊕ Fin (cnegUpperCount sh ε N) → (Fin (dimP β) → ℝ) → ℂ
  | Sum.inl k => csmp4Fup hR read (csampH β ε N) Jt ϑ k
  | Sum.inr k => cnegSFneg β lam hR read (cnegHm β ε N) Jm (csampW β ε N) I ϑ k

theorem cnegSFup_grid (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ)
    (s : Fin (clocUpperCount sh ε N) ⊕ Fin (cnegUpperCount sh ε N)) :
    CUpGridFunction (dimP β) R (cnegSFup lam sh ε N hR read Jt Jm I ϑ s) := by
  rcases s with k | k
  · exact csmp4Fup_grid hR read _ Jt ϑ k
  · exact cnegSFneg_grid lam hR read _ Jm _ I ϑ k

theorem cnegSFup_norm (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (I : Fin (dimP β) → ℤ) (ϑ : ℝ)
    (s : Fin (clocUpperCount sh ε N) ⊕ Fin (cnegUpperCount sh ε N)) (p : Fin (dimP β) → ℝ) :
    ‖cnegSFup lam sh ε N hR read Jt Jm I ϑ s p‖ ≤ 1 := by
  rcases s with k | k
  · exact csmp4Fup_norm hR read _ Jt ϑ k p
  · exact cnegSFneg_norm lam hR read _ Jm _ I ϑ k p

/-- The upper grid functions of case (B) at the base point `y`: copy `j` of group `i` uses the
frozen index of its argument `V i j y`. -/
def cnegSF (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (y : ℝ) :
    CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ :=
  fun b j => cnegSFup lam sh ε N hR read Jt Jm (cnegSIdx Jm (csampW β ε N) (V b.1 j y))
    (ccharSign b.1 * θ (en j)) b.2

/-- The grid version `G̃(z)` of the summand in case (B). -/
def cnegSGt (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j))) (V i j z)) *
    (∏ b : CNegUpperLabel sh ε N, ∏ j, cnegSF lam sh ε N θ en V hR read Jt Jm z b j
      (fun m => V b.1 j z * cnegUpperV ε N b m)) *
    (∏ i, ∏ j, e (ccharSign i * θ (en j) * (csmp4Term β (V i j z) (Jt * csampW β ε N) : ℝ)))

/-- The terminal constant of case (B) at `y`. -/
def cnegSTermC (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ) (y : ℝ) : ℂ :=
  ∏ i, ∏ j, e (ccharSign i * θ (en j) * (csmp4Term β (V i j y) (Jt * csampW β ε N) : ℝ))

theorem cnegS_norm_prod_le {ι : Type} [Fintype ι] (F : ι → ℂ) (hF : ∀ a, ‖F a‖ ≤ 1) :
    ‖∏ a, F a‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a

theorem cnegSTermC_norm (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ) (y : ℝ) :
    ‖cnegSTermC sh ε N θ en V Jt y‖ ≤ 1 :=
  cnegS_norm_prod_le _ fun i => cnegS_norm_prod_le _ fun j => by rw [norm_e]

theorem cnegSGt_norm (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (z : ℝ) :
    ‖cnegSGt lam sh ε N θ en Q₀ mm V hR read Jt Jm z‖ ≤ 1 := by
  unfold cnegSGt cnegSF
  have a2 := cnegS_norm_prod_le _ fun i => cnegS_norm_prod_le _ fun j =>
    cneg_lowerValue_norm_le (β := β) sh.g₀ ε N i (cnegS_lower_bounded (ccharSign i * θ (en j)))
      (V i j z)
  have a3 := cnegS_norm_prod_le (ι := CNegUpperLabel sh ε N) _ fun b =>
    cnegS_norm_prod_le _ fun j => cnegSFup_norm lam sh ε N hR read Jt Jm
      (cnegSIdx Jm (csampW β ε N) (V b.1 j z)) (ccharSign b.1 * θ (en j)) b.2
      (fun m => V b.1 j z * cnegUpperV ε N b m)
  have a4 := cnegS_norm_prod_le _ fun i => cnegS_norm_prod_le _ fun j =>
    (show ‖e (ccharSign i * θ (en j) * (csmp4Term β (V i j z) (Jt * csampW β ε N) : ℝ))‖ ≤ 1 by
      rw [norm_e])
  rw [norm_mul, norm_mul, norm_mul, norm_e]
  have := mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) zero_le_one) a4 (norm_nonneg _)
    (by norm_num)
  linarith

/-- Paper: c:arithmetic-sampling, case (B). On a translate `y + w`, `w = x + d_st t`, with the
terminal words and the frozen indices of `y`, the grid version is the terminal constant times
the integrand of the original mean of case (B) with polynomials `P i j`
(`P_ij(w) = R_ij(y + w)`), twist `tw` and grid functions `cnegSF … y`. -/
theorem cnegS_Gt_factor (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ)
    (P : Fin sh.ng → Fin sh.nS → Polynomial ℝ) (y : ℝ) (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (hV : ∀ i j, V i j (y + ((x : ℝ) + dst * t)) = (P i j).eval ((x : ℝ) + dst * t))
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval (mm i * (y + ((x : ℝ) + dst * t))))
    (hterm : ∀ i j, csmp4Term β (V i j (y + ((x : ℝ) + dst * t))) (Jt * csampW β ε N) =
      csmp4Term β (V i j y) (Jt * csampW β ε N))
    (hidx : ∀ i j, cnegSIdx (β := β) Jm (csampW β ε N) (V i j (y + ((x : ℝ) + dst * t))) =
      cnegSIdx Jm (csampW β ε N) (V i j y)) :
    cnegSGt lam sh ε N θ en Q₀ mm V hR read Jt Jm (y + ((x : ℝ) + dst * t)) =
      cnegSTermC sh ε N θ en V Jt y *
        csmp4Integrand (ι := CNegUpperLabel sh ε N) dst tw P Prod.fst (cnegUpperV ε N)
          (cnegSF lam sh ε N θ en V hR read Jt Jm y)
          (fun i j => cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j)))) x t := by
  unfold cnegSGt cnegSTermC csmp4Integrand cnegSF
  simp only [hterm, hidx]
  simp only [hV, ← htw]
  ring

/-- The actual summand of case (B): `∏_i e(±(Q_0(m_i z) + ∑_j θ_j z_λ(R_ij(z))))`. -/
def cnegSAct (lam : ℝ → ℤ) (sh : CSampLocalShape β) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (z : ℝ) : ℂ :=
  ∏ i, e (ccharSign i * (Q₀.eval (mm i * z) +
    ∑ j, θ (en j) * (cnegSScoreR β lam (V i j z) : ℝ)))

/-- Paper: c:arithmetic-sampling, case (B). On good grid cells (positive labels up to `J_t`,
negative labels up to `J_-`), for integer arguments `≥ 0` whose entry indices are at least
`J_- W`, the grid version of the summand is the actual summand. -/
theorem cnegS_Gt_eq_act (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (lam : ℝ → ℤ) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (Jt Jm : ℕ) (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (hA : csampA1 β ≤ csampH β ε N) (hAm : csampA1 β ≤ cnegHm β ε N)
    (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (z : ℝ) (vz : Fin sh.ng → Fin sh.nS → ℤ) (hvz : ∀ i j, V i j z = vz i j)
    (hpos : ∀ i j, 0 ≤ vz i j)
    (hent : ∀ i j, Jm * csampW β ε N ≤ ccharEntryIndex β (vz i j : ℝ))
    (hgood : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-((vz i j : ℝ) / β ^ (clocUpperB (β := β) ε N k)))) ∉ bad)
    (hgoodN : ∀ i j (k : Fin (cnegUpperCount sh ε N)), cnegHm β ε N + (k : ℕ) ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N) (vz i j : ℝ)) ∉ bad) :
    cnegSGt lam sh ε N θ en Q₀ mm V hR read Jt Jm z = cnegSAct lam sh θ en Q₀ mm V z := by
  set ϑ : Fin sh.ng → Fin sh.nS → ℝ := fun i j => ccharSign i * θ (en j) with hϑ
  -- regroup the upper product by copies
  have hB : ∏ b : CNegUpperLabel sh ε N, ∏ j, cnegSF lam sh ε N θ en V hR read Jt Jm z b j
      (fun m => V b.1 j z * cnegUpperV ε N b m) =
      ∏ i, ∏ j, ((∏ k : Fin (clocUpperCount sh ε N), csmp4Fup hR read (csampH β ε N) Jt
          (ϑ i j) k (fun m => (vz i j : ℝ) * clocUpperV (1 : Fld β) ε N (i, k) m)) *
        (∏ k : Fin (cnegUpperCount sh ε N), cnegSFneg β lam hR read (cnegHm β ε N) Jm
          (csampW β ε N) (cnegSIdx Jm (csampW β ε N) (vz i j : ℝ)) (ϑ i j) k
          (fun m => (vz i j : ℝ) * cnegUpV β ((cnegHm β ε N + k - 1) * csampW β ε N) m))) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_sum_type]
    unfold cnegSF
    simp only [hvz]
    rfl
  have hcopy : ∀ i j, cnegLowerValue β sh.g₀ ε N i (cnegLower (ϑ i j)) (V i j z) *
      (((∏ k : Fin (clocUpperCount sh ε N), csmp4Fup hR read (csampH β ε N) Jt
          (ϑ i j) k (fun m => (vz i j : ℝ) * clocUpperV (1 : Fld β) ε N (i, k) m)) *
        (∏ k : Fin (cnegUpperCount sh ε N), cnegSFneg β lam hR read (cnegHm β ε N) Jm
          (csampW β ε N) (cnegSIdx Jm (csampW β ε N) (vz i j : ℝ)) (ϑ i j) k
          (fun m => (vz i j : ℝ) * cnegUpV β ((cnegHm β ε N + k - 1) * csampW β ε N) m))) *
      e (ϑ i j * (csmp4Term β (V i j z) (Jt * csampW β ε N) : ℝ))) =
      e (ϑ i j * (cnegSScoreR β lam (V i j z) : ℝ)) := by
    intro i j
    rw [← mul_assoc, hvz]
    exact cnegS_copy_eq hP hd hcode lam sh ε N hR read bad hread hW Jt Jm hHJ hJ hHm hJm hA hAm
      hW0 hr₀ i (ϑ i j) (hpos i j) (hent i j) (hgood i j) (hgoodN i j)
  unfold cnegSGt
  rw [hB, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hcopy i j]
  unfold cnegSAct
  rw [csmp4_e_prod_prod, ← e_add, ← e_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hϑ]
  ring

end GelfondSarnak.PisotNumeration
