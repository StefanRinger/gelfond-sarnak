import GelfondSarnak.PisotNumeration.COstRClass

/-!
# The exact Ostrowski resonance: the resonant frequencies

Paper, Proposition `c:ostrowski-resonance` (proof): "The remaining terms are `(g₀/m)^{|S|}`
times the smaller residue indicator. On `n ≡ c (mod Bd_α)` one has `V_j(n) ≡ V_j(c)
(mod d_α)`. … the constant modes are precisely the main term in
c:ostrowski-resonance-formula. The extra factor `log(2X)` covers all five weights. There are only
fixed many classes. An additional fixed progression is inserted before this argument."

`costr_resonant`: for every `g ∣ d_α` and a fixed progression modulus `M`,
`∑_{n ∈ I ∩ 𝒫} h(n) ∏_{j∈S} 1_{z_α(V_j(n)) ≡ w_j (g)}
  = ∑_{c mod Bd_α} Haar(F_c) ∑_{n ∈ I ∩ 𝒫, n ≡ c (Bd_α)} h(n) + O(X^{1-c})`,
uniformly in the shifts, the words, the intervals and the residue of the progression.
The finitely many `n` with some `V_j(n) < 0` are absorbed in the error; on the others the
residue identity (`costr_pointwise`) turns the product into `F_{n mod Bd_α}` of the exact
circle variables, and `costr_equid` is applied on the classes modulo `T = Bd_α M`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Targets

variable {a : ℕ → ℕ} {A : ℕ}

/-- The Diophantine bound of c:ostrowski-detection in the form used by `costr_equid`. -/
theorem costr_alpha_dioph (hb : Bounded a A) :
    ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, (1 / (4 * ((A : ℝ) + 1))) / |(κ : ℝ)| ≤ |(κ : ℝ) * alpha a - u| := by
  intro κ hκ u
  rw [div_div]
  exact cost_dioph hb κ hκ u

theorem costr_prodInd_norm (g : ℕ) (S : Finset ℕ) (Z w : ℕ → ℤ) :
    ‖∏ j ∈ S, costrInd g (Z j) (w j)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    unfold costrInd; split_ifs <;> simp

/-- Paper: c:ostrowski-resonance (proof). The resonant part: the residue indicator modulo
`g ∣ d_α` is replaced by the class laws `Haar(F_c)`, with a power error, on a progression cut of
fixed modulus `M`, uniformly in the shifts, the words and the cut. -/
theorem costr_resonant (hb : Bounded a A) {j₀ : ℕ} {r s : ℤ}
    (hc : ResChoice a (dAlpha a A) j₀ r s) (P : Polynomial ℚ) (hP : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (g : ℕ)
    (hg : g ∣ dAlpha a A) (M : ℕ) (hM : 1 ≤ M) :
    ∃ cE CE : ℝ, 0 < cE ∧ cE ≤ 1 ∧ 0 ≤ CE ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
        cut.modulus = M → ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (wt.value n : ℂ) *
              ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) -
            ∑ c ∈ range (P.natDegree.factorial * dAlpha a A),
              cTermHaar (costrF a A P S b g j₀ r s c w) *
                ∑ n ∈ (cut.indices ⌊X⌋₊).filter
                    (fun n => n % (P.natDegree.factorial * dAlpha a A) = c),
                  (wt.value n : ℂ)‖ ≤ CE * X ^ (1 - cE) := by
  classical
  set d := dAlpha a A with hd
  set T₁ := P.natDegree.factorial * d with hT₁
  set T := T₁ * M with hT
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  have hT₁0 : 0 < T₁ := Nat.mul_pos (Nat.factorial_pos _) hd1
  have hT0 : 0 < T := Nat.mul_pos hT₁0 hM
  obtain ⟨N, hN⟩ := costr_F_piecewise hb P S g j₀ r s
  obtain ⟨cE, CE, hcE, hcE1, hCE, hequid⟩ := costr_equid (by positivity : (0 : ℝ) <
    1 / (4 * ((A : ℝ) + 1))) (costr_alpha_dioph hb) P.natDegree hP1 T₁ T hT₁0 hT0 N
  obtain ⟨n0, hn0⟩ := costr_eventually_nonneg hP1 hlead
  set n1 : ℕ := max n0 1 with hn1
  have hn1pos : (1 : ℝ) ≤ n1 := by exact_mod_cast le_max_right n0 1
  set C0 : ℝ := 2 * n1 * (1 + Real.log (2 * n1)) with hC0
  have hlog1 : 0 ≤ Real.log (2 * (n1 : ℝ)) := Real.log_nonneg (by linarith)
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  refine ⟨cE, C0 + T * CE, hcE, hcE1, by positivity, ?_⟩
  intro X hX wt cut hlo hup hmod b w
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X ^ (1 - cE) := Real.one_le_rpow (by linarith) (by linarith)
  set I := cut.indices ⌊X⌋₊ with hI
  set H : ℕ → ℂ := fun c => cTermHaar (costrF a A P S b g j₀ r s c w) with hH
  set F' : ℕ → ℂ := fun n => (wt.value n : ℂ) *
    costrF a A P S b g j₀ r s (n % T₁) w (costrParam (alpha a) P.natDegree T₁ n) with hF'
  -- (1) the pointwise identity for `n ≥ n₀`
  have hpt : ∀ n, n0 ≤ n → ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) =
      costrF a A P S b g j₀ r s (n % T₁) w (costrParam (alpha a) P.natDegree T₁ n) := by
    intro n hn
    unfold costrInd costrF
    rw [prod_boole]
    have hiff : (∀ j ∈ S, (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD g]) ↔
        (∀ j ∈ S, Gres a d j₀ r s (Vval P b j (n % T₁ : ℕ))
          (alpha a * Vval P b j 0 / d + ∑ l : Fin P.natDegree,
            (rowCoeff P j (l + 1) : ℝ) * costrParam (alpha a) P.natDegree T₁ n l) ≡ w j
            [ZMOD g]) := by
      refine forall₂_congr fun j _ => ?_
      have h := (costr_pointwise hb hc P hP b j n (n % T₁) rfl (hn0 b j n hn)).of_dvd
        (Int.natCast_dvd_natCast.2 hg)
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    simp only [hiff]
    rfl
  -- (2) the initial segment
  have hinit : ‖∑ n ∈ I, (wt.value n : ℂ) *
      ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) - ∑ n ∈ I, F' n‖ ≤ C0 := by
    rw [← sum_sub_distrib]
    have hfil : ∑ n ∈ I, ((wt.value n : ℂ) *
        ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) - F' n) =
        ∑ n ∈ I.filter (fun n => n < n0), ((wt.value n : ℂ) *
          ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) - F' n) := by
      refine (sum_filter_of_ne fun n _ hne => ?_).symm
      by_contra hlt
      push Not at hlt
      apply hne
      rw [hF', hpt n hlt, sub_self]
    rw [hfil]
    have hsub : I.filter (fun n => n < n0) ⊆ range n1 := by
      intro n hn
      have := (mem_filter.1 hn).2
      exact mem_range.2 (lt_of_lt_of_le this (le_max_left _ _))
    calc _ ≤ ∑ n ∈ I.filter (fun n => n < n0), 2 * (1 + Real.log (2 * n1)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
          have hnn : (n : ℝ) ≤ 2 * n1 := by
            have : n < n1 := mem_range.1 (hsub hn)
            have : (n : ℝ) ≤ n1 := by exact_mod_cast this.le
            linarith
          have hw := cterm_weight_norm_le hn1pos wt n hnn
          rw [hF']
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have h1 := costr_prodInd_norm g S (fun j => (z a (Vval P b j n).toNat : ℤ)) w
          have h2 := costr_F_norm (a := a) (A := A) P S b g j₀ r s (n % T₁) w
            (costrParam (alpha a) P.natDegree T₁ n)
          have h3 : 0 ≤ ‖(wt.value n : ℂ)‖ := norm_nonneg _
          nlinarith
      _ = ((I.filter (fun n => n < n0)).card : ℝ) * (2 * (1 + Real.log (2 * n1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n1 : ℝ) * (2 * (1 + Real.log (2 * n1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := card_le_card hsub
          rw [card_range] at this
          exact_mod_cast this
      _ = C0 := by rw [hC0]; ring
  -- (3) the classes modulo `T`
  have hMT : cut.modulus ∣ T := by rw [hmod, hT]; exact dvd_mul_left _ _
  have hT₁T : T₁ ∣ T := by rw [hT]; exact dvd_mul_right _ _
  set L := ⌈cut.lower⌉₊ with hL
  set U := min ⌊cut.upper⌋₊ ⌊X⌋₊ with hU
  have hL1 : 1 ≤ L := by
    rw [hL]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hUX : (U : ℝ) ≤ X := by
    have : U ≤ ⌊X⌋₊ := min_le_right _ _
    exact (Nat.cast_le.2 this).trans (Nat.floor_le hX0.le)
  set Ucl := (range T).filter (fun u : ℕ => Int.ModEq (cut.modulus : ℤ) (u : ℤ) cut.residue)
  have hmain : ∑ c ∈ range T₁, H c * ∑ n ∈ I.filter (fun n => n % T₁ = c), (wt.value n : ℂ) =
      ∑ n ∈ I, H (n % T₁) * (wt.value n : ℂ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun n => n % T₁) (t := range T₁)
      (fun n _ => mem_range.2 (Nat.mod_lt _ hT₁0)) (fun n => H (n % T₁) * (wt.value n : ℂ))]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [(mem_filter.1 hn).2]
  have hsplit : ∑ n ∈ I, F' n - ∑ n ∈ I, H (n % T₁) * (wt.value n : ℂ) =
      ∑ u ∈ Ucl, (∑ n ∈ (Icc L U).filter (fun n => n % T = u), (wt.value n : ℂ) *
          costrF a A P S b g j₀ r s (u % T₁) w (costrParam (alpha a) P.natDegree T₁ n) -
        H (u % T₁) * ∑ n ∈ (Icc L U).filter (fun n => n % T = u), (wt.value n : ℂ)) := by
    rw [hI, costr_cut_classes cut ⌊X⌋₊ T hT0 hMT hlo,
      costr_cut_classes cut ⌊X⌋₊ T hT0 hMT hlo, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    congr 1
    · refine sum_congr rfl fun n hn => ?_
      have hnu : n % T₁ = u % T₁ := by
        rw [← (mem_filter.1 hn).2, Nat.mod_mod_of_dvd n hT₁T]
      simp only [hF', hnu]
    · refine sum_congr rfl fun n hn => ?_
      have hnu : n % T₁ = u % T₁ := by
        rw [← (mem_filter.1 hn).2, Nat.mod_mod_of_dvd n hT₁T]
      rw [hnu, mul_comm]
  have hcls : ‖∑ n ∈ I, F' n - ∑ n ∈ I, H (n % T₁) * (wt.value n : ℂ)‖ ≤ T * (CE * X ^ (1 - cE)) := by
    rw [hsplit]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _u ∈ Ucl, CE * X ^ (1 - cE) := by
          refine sum_le_sum fun u hu => ?_
          have huT : u < T := mem_range.1 (mem_filter.1 hu).1
          exact hequid X hX _ (fun t => costr_F_norm P S b g j₀ r s (u % T₁) w t)
            (hN b (u % T₁) w) wt L U u hL1 hUX huT
      _ = (Ucl.card : ℝ) * (CE * X ^ (1 - cE)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ T * (CE * X ^ (1 - cE)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : Ucl.card ≤ T := (card_le_card (filter_subset _ _)).trans (card_range T).le
          exact_mod_cast this
  -- (4) assembly
  have heq : ∑ n ∈ I, (wt.value n : ℂ) *
        ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) -
      ∑ c ∈ range T₁, H c * ∑ n ∈ I.filter (fun n => n % T₁ = c), (wt.value n : ℂ) =
      (∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd g (z a (Vval P b j n).toNat) (w j) -
        ∑ n ∈ I, F' n) +
      (∑ n ∈ I, F' n - ∑ n ∈ I, H (n % T₁) * (wt.value n : ℂ)) := by
    rw [hmain]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ C0 + T * (CE * X ^ (1 - cE)) := add_le_add hinit hcls
    _ ≤ C0 * X ^ (1 - cE) + T * (CE * X ^ (1 - cE)) := by
        gcongr; exact le_mul_of_one_le_right hC00 hX1
    _ = (C0 + T * CE) * X ^ (1 - cE) := by ring

end GelfondSarnak.PisotNumeration.COst
