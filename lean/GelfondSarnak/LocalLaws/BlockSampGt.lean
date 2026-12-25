import GelfondSarnak.LocalLaws.BlockSampWord

/-!
# Block sampling: the grid version of one prescribed summand

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`: "Prescribe the first and last
`m` letters of each piece and expand in their indicators. [...] Each summand is a product of
internal phase factors times endpoint indicators and a constant phase from the crossing blocks.
[...] The replacement by square-grid words at heights `H<r≤J_0` is made before translation.
[...] Even after replacement the expression defines a bounded function [...] by treating each
prescription separately. [...] At heights `2≤r≤H` the internal phases and indicator functions
are exact functions of the digits of the circle variable. The upper readouts are functions on
the squares of denominator `⌈Q^5⌉` as required and are one above `J_0`. At the first window of
group `g` we have the function in Lemma `cllt:blockcube` with signed frequency `±θ`."

Copies of `PisotNumeration.COst.costsFup`, `costsGt`, `costsTermC`, `costsAct`, `costs_Gt_factor` and
`costs_Gt_eq_act` (files `PisotNumeration/COstSGt.lean`, `PisotNumeration/COstSGtAct.lean`) for the block score at
`a ≡ 1`, one summand per prescription `p` (a prescription of every piece of every group):

* `BsampP`: the prescriptions; `bsampDisc`, `bsampBend`, `bsampLowF`: the lower factors
  (`blockRet` with signed frequency at the first window);
* `bsampFup`: the grid function of an upper label (the piece factor of the grid-read word);
* `bsampTerm`: the terminal constant (high words and crossing blocks);
* `bsampGt p`: the grid version of the summand of `p`; `bsampAct`: the actual summand;
* `bsamp_Gt_factor`: on a translate with unchanged terminal constant, `bsampGt p` is the
  terminal constant times the integrand of the original mean;
* **`bsamp_Gt_sum_eq_act`**: off the near-boundary points of the used upper windows,
  `∑_p bsampGt p = bsampAct` (the prescription expansion `bsamp_expand`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The prescriptions: for every group and every piece `k ≤ J_t` the first and last `m`
letters. -/
abbrev BsampP (ng Jt m : ℕ) := Fin ng → Fin (Jt + 1) → (Fin m → Fin 2) × (Fin m → Fin 2)

/-! ### Auxiliary lemmas -/

theorem bsamp_prod_one {n : ℕ} (hn : n = 1) (G : Fin n → ℂ) :
    ∏ j, G j = G ⟨0, by omega⟩ := by
  subst hn; rw [Fin.prod_univ_one]; rfl

theorem bsamp_sum_one {n : ℕ} (hn : n = 1) (G : Fin n → ℝ) :
    ∑ j, G j = G ⟨0, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_one]; rfl

section gt

variable {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (m : ℕ) (F : (Fin m → ℕ) → ℤ) (θ : ℝ)
  (Q₀ : Polynomial ℝ) {R : ℕ} (hR : 0 < R) (Jt : ℕ)

/-- The window functions of group `i` with prescription `p`. -/
def bsampDisc (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (r : ℕ) (w : List ℕ) : ℂ :=
  bsampWinF m F (costlh fibOneA ε N 1) (ccharSign i * θ) r (bsampPr (p i) (r - 1)) w

/-- The end function of the first window of group `i`. -/
def bsampBend (p : BsampP sh.ng Jt m) (i : Fin sh.ng) : (Fin m → ℕ) → (Fin m → ℕ) → ℂ :=
  bsampInd (bsampPr (p i) 0).1 (bsampPr (p i) 0).2

/-- The lower factors of group `i`: the window functions, and at the first window `blockRet` with
the signed frequency `±θ`. -/
def bsampLowF (p : BsampP sh.ng Jt m) (i : Fin sh.ng) : COstRFactors :=
  ⟨bsampDisc ε N m F θ Jt p i,
    blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bsampBend m Jt p i)⟩

/-- The grid function of the upper label `k` (window `r = H + 1 + k`) of group `i`: the piece
factor of the grid-read word if `r ≤ J_t`, and `1` otherwise. -/
def bsampFup (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (k : ℕ) (y : Fin 2 → ℝ) : ℂ :=
  if costlH ε + 1 + k ≤ Jt then
    bsampWinF m F (costlh fibOneA ε N 1) (ccharSign i * θ) (costlH ε + 1 + k)
      (bsampPr (p i) (costlH ε + k))
      (bsampReadWord fibOneA (costlh fibOneA ε N (costlH ε + k))
        (costlh fibOneA ε N (costlH ε + 1 + k)) R hR y)
  else 1

/-- The terminal constant at `y`: the high words and the crossing blocks of all copies. -/
def bsampTerm (p : BsampP sh.ng Jt m) (y : ℤ) : ℂ :=
  ∏ i, ∏ j, (bsampHigh m F (ccharSign i * θ) (costlh fibOneA ε N Jt + 1) (bsampPr (p i) Jt)
      (costsVN pp i j y) * eR (ccharSign i * θ * (bsampCross F (p i) : ℝ)))

/-- The grid version `G̃_p(z)` of the summand of the prescription `p`. -/
def bsampGt (p : BsampP sh.ng Jt m) (z : ℤ) : ℂ :=
  GelfondSarnak.e (∑ i, ccharSign i * Q₀.eval ((pp.mm i : ℝ) * z)) *
    (∏ i, ∏ j, costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt p i)
      (costsVR pp i j z)) *
    (∏ b : Fin sh.ng × Fin (costlUpperCount sh ε), ∏ j,
      bsampFup ε N m F θ hR Jt p b.1 b.2
        (fun m' => costsVR pp b.1 j z * costlUpperV fibOneA sh ε N b m')) *
    bsampTerm pp ε N m F θ Jt p z

/-- The actual summand `∏_i e(±(Q_0(m_i z) + ∑_j θ f(R_ij(z))))`. -/
def bsampAct (n : ℤ) : ℂ :=
  ∏ i, GelfondSarnak.e (ccharSign i * (Q₀.eval ((pp.mm i : ℝ) * n) +
    ∑ j, θ * (blockF m F (costsVN pp i j n) : ℝ)))

/-! ### Bounds and grid functions -/

theorem bsamp_mul_le_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (_hy : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 := by nlinarith

theorem bsamp_prod_norm_le {ι : Type} [Fintype ι] (G : ι → ℂ) (hG : ∀ i, ‖G i‖ ≤ 1) :
    ‖∏ i, G i‖ ≤ 1 := by
  rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hG i

theorem bsamp_fprod_norm_le {ι : Type} (s : Finset ι) (G : ι → ℂ) (hG : ∀ i ∈ s, ‖G i‖ ≤ 1) :
    ‖∏ i ∈ s, G i‖ ≤ 1 := by
  rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => hG i hi

theorem bsampDisc_norm (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (r : ℕ) (w : List ℕ) :
    ‖bsampDisc ε N m F θ Jt p i r w‖ ≤ 1 :=
  bsampWinF_norm _ _ _ _ _ _ _

theorem bsampBend_norm (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (x y : Fin m → ℕ) :
    ‖bsampBend m Jt p i x y‖ ≤ 1 :=
  bsampInd_norm _ _ _ _

theorem bsampLowF_bounded (p : BsampP sh.ng Jt m) (i : Fin sh.ng) :
    (bsampLowF ε N m F θ Jt p i).Bounded :=
  ⟨fun r w => bsampDisc_norm ε N m F θ Jt p i r w,
    fun w => bsamp_blockRet_norm m F _ _ _ (bsampBend_norm m Jt p i) w⟩

theorem bsampFup_norm (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (k : ℕ) (y : Fin 2 → ℝ) :
    ‖bsampFup ε N m F θ hR Jt p i k y‖ ≤ 1 := by
  unfold bsampFup
  split_ifs
  · exact bsampWinF_norm _ _ _ _ _ _ _
  · simp

theorem bsampFup_grid (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (k : ℕ) :
    CUpGridFunction 2 R (bsampFup ε N m F θ hR Jt p i k) := by
  unfold bsampFup
  split_ifs
  · exact bsamp_read_grid _ _ R hR _
  · intro _ _ _; rfl

theorem bsamp_lowerValue_norm (p : BsampP sh.ng Jt m) (i : Fin sh.ng) (x : ℝ) :
    ‖costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt p i) x‖ ≤ 1 := by
  unfold costrLowerValue
  rw [norm_mul]
  have h1 := bsamp_fprod_norm_le (costlDisc sh.g₀ ε i) _ fun r _ =>
    (bsampLowF_bounded ε N m F θ Jt p i).1 r (costlWin fibOneA ε N r (alpha fibOneA * x))
  have h2 : ‖(if i = sh.g₀ then (bsampLowF ε N m F θ Jt p i).ret
      (costlWin fibOneA ε N 1 (alpha fibOneA * x)) else 1)‖ ≤ 1 := by
    split_ifs
    · exact (bsampLowF_bounded ε N m F θ Jt p i).2 _
    · simp
  exact bsamp_mul_le_one (norm_nonneg _) h1 (norm_nonneg _) h2

theorem bsampTerm_norm (p : BsampP sh.ng Jt m) (y : ℤ) :
    ‖bsampTerm pp ε N m F θ Jt p y‖ ≤ 1 :=
  bsamp_prod_norm_le _ fun i => bsamp_prod_norm_le _ fun j => by
    rw [norm_mul, bsamp_eR_norm, mul_one]; exact bsampHigh_norm _ _ _ _ _ _

theorem bsampGt_norm (p : BsampP sh.ng Jt m) (z : ℤ) :
    ‖bsampGt pp ε N m F θ Q₀ hR Jt p z‖ ≤ 1 := by
  unfold bsampGt
  have a2 := bsamp_prod_norm_le _ fun i => bsamp_prod_norm_le _ fun j =>
    bsamp_lowerValue_norm ε N m F θ Jt p i (costsVR pp i j z)
  have a3 := bsamp_prod_norm_le (ι := Fin sh.ng × Fin (costlUpperCount sh ε)) _ fun b =>
    bsamp_prod_norm_le _ fun j => bsampFup_norm ε N m F θ hR Jt p b.1 b.2
      (fun m' => costsVR pp b.1 j z * costlUpperV fibOneA sh ε N b m')
  have a4 := bsampTerm_norm pp ε N m F θ Jt p z
  rw [norm_mul, norm_mul, norm_mul, GelfondSarnak.norm_e, one_mul]
  exact bsamp_mul_le_one (by positivity) (bsamp_mul_le_one (norm_nonneg _) a2 (norm_nonneg _) a3)
    (norm_nonneg _) a4

/-! ### The factorization on translates -/

/-- Paper: c:ostrowski-sampling, Section `cllt:block-transfer`. Copy of
`PisotNumeration.COst.costs_Gt_factor`: on a translate `y + w`, `w = x + D t`, with the terminal constant
of `y`, the grid version of the summand of `p` is the terminal constant times the integrand of the
original mean of the datum at `y` with twist `tw`. -/
theorem bsamp_Gt_factor (p : BsampP sh.ng Jt m) (y : ℤ) (D : ℕ) (tw : MvPolynomial (Fin 2) ℝ)
    (x t : ℤ)
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval ((pp.mm i : ℝ) * (((y + x + D * t : ℤ)) : ℝ)))
    (hterm : bsampTerm pp ε N m F θ Jt p (y + x + D * t) = bsampTerm pp ε N m F θ Jt p y) :
    bsampGt pp ε N m F θ Q₀ hR Jt p (y + x + D * t) =
      bsampTerm pp ε N m F θ Jt p y *
        csmp4Integrand (ι := Fin sh.ng × Fin (costlUpperCount sh ε)) D tw
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (costlUpperV fibOneA sh ε N)
          (fun b _ => bsampFup ε N m F θ hR Jt p b.1 b.2)
          (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt p i)) x t := by
  have hV : ∀ i j, costsVR pp i j (((y + x + D * t : ℤ)) : ℝ) =
      (csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y).eval
        ((x : ℝ) + D * t) := by
    intro i j
    rw [csmp2PolyX_eval]
    unfold costsVR
    push_cast
    ring_nf
  unfold bsampGt csmp4Integrand
  rw [hterm]
  simp only [hV, ← htw]
  ring

/-! ### The grid version equals the actual summand -/

/-- Multiplicative copy of `PisotNumeration.COst.costs_reindex`: the used upper labels `k` with
`H + 1 + k ≤ J_t` are the windows `H < r ≤ J_t`. -/
theorem bsamp_reindex (UC H Jt : ℕ) (hJ : Jt ≤ H + UC) (g : ℕ → ℂ) :
    ∏ k : Fin UC, (if H + 1 + (k : ℕ) ≤ Jt then g (H + 1 + k) else 1) = ∏ r ∈ Ioc H Jt, g r := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if H + 1 + k ≤ Jt then g (H + 1 + k) else 1) UC,
    ← prod_filter]
  have hf : (range UC).filter (fun k => H + 1 + k ≤ Jt) = range (Jt - H) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hf]
  have h2 : Ioc H Jt = Ico (H + 1) (Jt + 1) := by
    ext r; simp only [mem_Ioc, mem_Ico]; omega
  rw [h2, prod_Ico_eq_prod_range, show Jt + 1 - (H + 1) = Jt - H by omega]

/-- The lower value with the factors `bsampLowF` is the product of the window functions over the
lower windows `1 ≤ r ≤ H`. -/
theorem bsamp_lowerValue_eq (p : BsampP sh.ng Jt m) (hH : 1 ≤ costlH ε) (i : Fin sh.ng)
    (x : ℝ) :
    costrLowerValue fibOneA sh.g₀ ε N i (bsampLowF ε N m F θ Jt p i) x =
      ∏ r ∈ Icc 1 (costlH ε), bsampDisc ε N m F θ Jt p i r
        (costlWin fibOneA ε N r (alpha fibOneA * x)) := by
  unfold costrLowerValue
  by_cases hi : i = sh.g₀
  · rw [ite_eq_left hi]
    have hD : costlDisc sh.g₀ ε i = (Icc 1 (costlH ε)).erase 1 := by
      ext r; simp only [costlDisc, hi, mem_filter, mem_Icc, mem_erase, true_and]; omega
    rw [hD, ← prod_erase_mul _ _ (mem_Icc.mpr ⟨le_rfl, hH⟩ : 1 ∈ Icc 1 (costlH ε))]
    congr 1
  · rw [ite_eq_right hi, mul_one]
    have hD : costlDisc sh.g₀ ε i = Icc 1 (costlH ε) := by
      ext r; simp [costlDisc, hi]
    rw [hD]
    rfl


/-- Paper: Section `cllt:block-transfer`. Copy of `PisotNumeration.COst.costs_Gt_eq_act`: off the
near-boundary points of the used upper windows, and when the high words have length at least `m`,
the sum over the prescriptions of the grid versions is the actual summand. -/
theorem bsamp_Gt_sum_eq_act (hm : 1 ≤ m) (hnS : sh.nS = 1)
    (hQ : (2 : ℝ) ^ (m + 1) < costlQ ε N) (hH : 1 ≤ costlH ε) (hHJ : costlH ε ≤ Jt)
    (hJ : Jt ≤ costlH ε + costlUpperCount sh ε) (n : ℤ)
    (hVN : ∀ i j, ((costsVN pp i j n : ℕ) : ℝ) = costsVR pp i j n)
    (htop : ∀ i j, costlh fibOneA ε N Jt + m ≤ fibTop (costsVN pp i j n))
    (hgood : ∀ i j (k : Fin (costlUpperCount sh ε)), costlH ε + 1 + (k : ℕ) ≤ Jt →
      ((costsVN pp i j n : ℕ) : ℝ) • bvec fibOneA (costlh fibOneA ε N (costlH ε + 1 + k)) ∉
        costlNearB fibOneA (costlh fibOneA ε N (costlH ε + k))
          (costlh fibOneA ε N (costlH ε + 1 + k)) (1 / R)) :
    ∑ p : BsampP sh.ng Jt m, bsampGt pp ε N m F θ Q₀ hR Jt p n = bsampAct pp m F θ Q₀ n := by
  classical
  have hb := fibOneA_bounded
  set H := costlH ε with hHd
  set h := costlh fibOneA ε N with hhd
  have hJt1 : 1 ≤ Jt := le_trans hH hHJ
  have hQ1 : ((1 : ℕ) : ℝ) + 1 < costlQ ε N := by
    have : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  have hsm : StrictMono h := costs_h_strictMono hb hQ1
  have hQQ : 1 < costlQ ε N := by linarith
  have hh1 : ∀ r, 1 ≤ r → 1 ≤ h r := fun r hr =>
    (costl_first_bounds hb (one_lt_pow₀ hQQ (by omega))).1
  have hgap : ∀ r, 1 ≤ r → h (r - 1) + m + 1 ≤ h r := fun r hr =>
    bsamp_gap fibOneA hb m (by push_cast; norm_num; exact hQ) hr
  have hh0 : h 0 = 0 := costl_h_zero ε N
  set j₀ : Fin sh.nS := ⟨0, by omega⟩ with hj₀
  have hone : ∀ G : Fin sh.nS → ℂ, ∏ j, G j = G j₀ := fun G => bsamp_prod_one hnS G
  have hone' : ∀ G : Fin sh.nS → ℝ, ∑ j, G j = G j₀ := fun G => bsamp_sum_one hnS G
  set v : Fin sh.ng → ℕ := fun i => costsVN pp i j₀ n with hv
  -- the factor of one group
  set T : Fin sh.ng → (Fin (Jt + 1) → (Fin m → Fin 2) × (Fin m → Fin 2)) → ℂ := fun i q =>
    (∏ r ∈ Icc 1 Jt, bsampWinF m F (h 1) (ccharSign i * θ) r (bsampPr q (r - 1))
        (bsampDigW fibOneA (h (r - 1)) (h r) (v i))) *
      bsampHigh m F (ccharSign i * θ) (h Jt + 1) (bsampPr q Jt) (v i) *
      eR (ccharSign i * θ * (bsampCross F q : ℝ)) with hT
  have hTsum : ∀ i, ∑ q, T i q = eR (ccharSign i * θ * (blockF m F (v i) : ℝ)) := by
    intro i
    exact (bsamp_expand m hm F (ccharSign i * θ) h hh0 Jt hJt1 hgap (v i) (htop i j₀)).symm
  -- one prescription
  have hGt : ∀ p : BsampP sh.ng Jt m, bsampGt pp ε N m F θ Q₀ hR Jt p n =
      GelfondSarnak.e (∑ i, ccharSign i * Q₀.eval ((pp.mm i : ℝ) * n)) * ∏ i, T i (p i) := by
    intro p
    unfold bsampGt bsampTerm
    rw [Fintype.prod_prod_type]
    simp only [hone]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hT]
    rw [bsamp_lowerValue_eq ε N m F θ Jt p hH i]
    -- lower windows
    have hlow : ∏ r ∈ Icc 1 H, bsampDisc ε N m F θ Jt p i r
        (costlWin fibOneA ε N r (alpha fibOneA * costsVR pp i j₀ n)) =
        ∏ r ∈ Icc 1 H, bsampWinF m F (h 1) (ccharSign i * θ) r (bsampPr (p i) (r - 1))
          (bsampDigW fibOneA (h (r - 1)) (h r) (v i)) := by
      refine prod_congr rfl fun r _ => ?_
      unfold bsampDisc costlWin
      rw [← hVN i j₀, bsamp_lower_word hb]
    -- upper windows
    have hup : ∏ k : Fin (costlUpperCount sh ε), bsampFup ε N m F θ hR Jt p i k
        (fun m' => costsVR pp i j₀ n * costlUpperV fibOneA sh ε N (i, k) m') =
        ∏ r ∈ Ioc H Jt, bsampWinF m F (h 1) (ccharSign i * θ) r (bsampPr (p i) (r - 1))
          (bsampDigW fibOneA (h (r - 1)) (h r) (v i)) := by
      rw [← bsamp_reindex (costlUpperCount sh ε) H Jt hJ]
      refine prod_congr rfl fun k _ => ?_
      unfold bsampFup
      split_ifs with hkJ
      · rw [show H + 1 + (k : ℕ) - 1 = H + k by omega]
        congr 1
        have e1 : (fun m' => costsVR pp i j₀ n * costlUpperV fibOneA sh ε N (i, k) m') =
            (fun m' => ((v i : ℕ) : ℝ) * bvec fibOneA (h (H + 1 + k)) m') := by
          funext m'
          rw [hv]; simp only
          rw [hVN i j₀]
          rfl
        rw [e1]
        exact bsamp_upper_read hb hR (hh1 _ (by omega)) (hsm (by omega)) _ (hgood i j₀ k hkJ)
      · rfl
    have hU : Icc 1 H ∪ Ioc H Jt = Icc 1 Jt := by
      ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    rw [hlow, hup, ← mul_assoc, ← prod_union (Finset.disjoint_left.mpr fun r h1 h2 => by
      rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega), hU, mul_assoc, mul_assoc]
  -- the sum over the prescriptions
  rw [sum_congr rfl fun p _ => hGt p, ← mul_sum,
    ← Fintype.prod_sum (fun i q => T i q)]
  simp only [hTsum]
  unfold bsampAct
  simp only [hone']
  rw [GelfondSarnak.e_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [eR_eq_e, ← GelfondSarnak.e_add]
  congr 1
  rw [hv]
  ring

end gt

end GelfondSarnak.LocalLaws
