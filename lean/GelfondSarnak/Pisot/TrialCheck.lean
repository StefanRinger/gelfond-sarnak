import GelfondSarnak.Pisot.TrialBox

/-!
# The displacements at the protected cuts (Appendix E, proof of Lemma `d:pisot-trial`)

"At the lower cut both displacements are lattice vectors of tiny conjugates, at the inner cut of
the contact `e` the `a`-displacement is tiny and the `τ`-displacement a lattice vector, and at the
upper cut both are tiny."

* `CertData`: the integral data of the certificates (`A_e = p u_e`, `∑ β^{iΛ_e} = p w_e`,
  `Δ_e = β^{m_e} δ_e`).
* `sA_lattice`, `sT_lattice_low`, `sT_lattice_in`, `sA_tiny`, `sT_tiny`: the five checks.
* `contracts_of_windows`: contraction of a box from resets at depths in the test windows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]
variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The integral data of the certificates of a design: `p u_e = A_e`, `p w_e = ∑_{i ≤ nr}
β^{iΛ_e}`, `Δ_e = β^{m_e} δ_e` with `δ_e ∈ Ds`, and `0 ≤ A_e < η β^{m_e}`. -/
structure CertData {Fr : PisotFrame (lowFirst M) β} (X : Design Fr) (p : ℕ) (η : ℝ)
    (Ds : Finset (Fld β)) where
  uK : ℕ → Fld β
  wK : ℕ → Fld β
  δ : ℕ → Fld β
  hu : ∀ e, (p : Fld β) * uK e =
    PisotFrame.valK (X.Y e true false) - PisotFrame.valK (X.Y e false false)
  hum : ∀ e, ((uK e : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)
  hw : ∀ e, (p : Fld β) * wK e = ∑ i ∈ Finset.range (X.nr + 1), gen β ^ (i * X.Λ e)
  hwm : ∀ e, ((wK e : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ)
  hδ : ∀ e, e < X.nc → δ e ∈ Ds
  hδ0 : ∀ e, 0 ≤ ((δ e : Fld β) : ℝ)
  hΔ : ∀ e a, PisotFrame.valK (X.Y e a true) - PisotFrame.valK (X.Y e a false) =
    gen β ^ (X.Y e false false).length * δ e
  ha0 : ∀ e, 0 ≤ valLF β (X.Y e true false) - valLF β (X.Y e false false)
  haη : ∀ e, valLF β (X.Y e true false) - valLF β (X.Y e false false) <
    η * β ^ (X.Y e false false).length

theorem beta_mem_adjoin : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
  Algebra.subset_adjoin (Set.mem_singleton β)

namespace CertData

variable {Fr : PisotFrame (lowFirst M) β} {X : Design Fr} {p : ℕ} {η : ℝ} {Ds : Finset (Fld β)}
  (Cd : CertData X p η Ds)

theorem hu_real (e : ℕ) : valLF β (X.Y e true false) - valLF β (X.Y e false false) =
    p * (Cd.uK e : ℝ) := by
  have h := congrArg (fun y : Fld β => (y : ℝ)) (Cd.hu e)
  push_cast [coe_valK] at h
  linarith

theorem hΔ_real (e : ℕ) (a : Bool) : valLF β (X.Y e a true) - valLF β (X.Y e a false) =
    β ^ (X.Y e false false).length * (Cd.δ e : ℝ) := by
  have h := congrArg (fun y : Fld β => (y : ℝ)) (Cd.hΔ e a)
  push_cast [coe_valK, coe_gen] at h
  exact h

theorem hw_real (e : ℕ) : (p : ℝ) * (Cd.wK e : ℝ) = X.gsum e := by
  have h := congrArg (fun y : Fld β => (y : ℝ)) (Cd.hw e)
  push_cast [coe_gen] at h
  rw [h]; rfl

include Cd in
theorem hτc (e : ℕ) : valLF β (X.Y e true true) - valLF β (X.Y e true false) =
    valLF β (X.Y e false true) - valLF β (X.Y e false false) := by
  rw [Cd.hΔ_real e true, Cd.hΔ_real e false]

theorem uK_nonneg (hp : 0 < p) (e : ℕ) : 0 ≤ (Cd.uK e : ℝ) := by
  have h1 := Cd.ha0 e
  rw [Cd.hu_real e] at h1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  exact nonneg_of_mul_nonneg_right (by linarith) hp'

theorem integral_uK (e : ℕ) : IsIntegral ℤ (Cd.uK e) := isIntegral_of_coe_mem (Cd.hum e)

theorem integral_wK (e : ℕ) : IsIntegral ℤ (Cd.wK e) := isIntegral_of_coe_mem (Cd.hwm e)

theorem norm_uK_le {Cw : ℝ} (hCw : ∀ σ : Emb β, σ ≠ realEmb β → ∀ w : List (Dig β),
    ‖σ (PisotFrame.valK (β := β) w)‖ ≤ Cw) {σ : Emb β} (hσ : σ ≠ realEmb β) (e : ℕ) :
    (p : ℝ) * ‖σ (Cd.uK e)‖ ≤ 2 * Cw := by
  have h := congrArg σ (Cd.hu e)
  rw [map_mul, map_natCast, map_sub] at h
  have e1 : (p : ℝ) * ‖σ (Cd.uK e)‖ = ‖(p : ℂ) * σ (Cd.uK e)‖ := by
    rw [norm_mul, Complex.norm_natCast]
  rw [e1, h]
  calc ‖σ (PisotFrame.valK (X.Y e true false)) - σ (PisotFrame.valK (X.Y e false false))‖
      ≤ ‖σ (PisotFrame.valK (X.Y e true false))‖ + ‖σ (PisotFrame.valK (X.Y e false false))‖ :=
        norm_sub_le _ _
    _ ≤ Cw + Cw := add_le_add (hCw σ hσ _) (hCw σ hσ _)
    _ = 2 * Cw := by ring

theorem norm_wK_le (hP : IsPisot β) {σ : Emb β} (hσ : σ ≠ realEmb β) (e : ℕ) :
    (p : ℝ) * ‖σ (Cd.wK e)‖ ≤ X.nr + 1 := by
  have h := congrArg σ (Cd.hw e)
  rw [map_mul, map_natCast] at h
  have e1 : (p : ℝ) * ‖σ (Cd.wK e)‖ = ‖(p : ℂ) * σ (Cd.wK e)‖ := by
    rw [norm_mul, Complex.norm_natCast]
  rw [e1, h]
  have := norm_emb_geom_le hP σ hσ (X.Λ e) (X.nr + 1)
  push_cast at this
  exact this

end CertData

/-- `‖σ(q β^g a)‖ ≤ ε_c B` when `p ‖σ a‖ ≤ B`, `q ≤ p` and `‖σ β‖^g ≤ ε_c`. -/
theorem norm_conj_scaled {p q g Gs : ℕ} (hqp : q ≤ p) {εc B : ℝ} (hεc0 : 0 ≤ εc)
    (hεc : ∀ g, Gs ≤ g → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (gen β)‖ ^ g ≤ εc) (hg : Gs ≤ g)
    {a : Fld β} {σ : Emb β} (hσ : σ ≠ realEmb β) (ha : (p : ℝ) * ‖σ a‖ ≤ B) :
    ‖σ ((q : Fld β) * gen β ^ g * a)‖ ≤ εc * B := by
  rw [map_mul, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have h1 := hεc g hg σ hσ
  have h2 : (q : ℝ) * ‖σ a‖ ≤ p * ‖σ a‖ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hqp) (norm_nonneg _)
  calc (q : ℝ) * ‖σ (gen β)‖ ^ g * ‖σ a‖ = ‖σ (gen β)‖ ^ g * (q * ‖σ a‖) := by ring
    _ ≤ εc * (p * ‖σ a‖) := mul_le_mul h1 h2 (by positivity) hεc0
    _ ≤ εc * B := mul_le_mul_of_nonneg_left ha hεc0

namespace Design

variable {Fr : PisotFrame (lowFirst M) β} (X : Design Fr)

/-- The top `L + 2|z| + |regions|` of the regions in the first word. -/
def top (L : ℕ) : ℕ := L + 2 * Fr.z.length + (X.regions baseSel).length

theorem slot_add_le {e : ℕ} (he : e < X.nc) (L : ℕ) :
    X.slot L e + (X.Y e false false).length ≤ X.top L := by
  have h1 := X.lt_reg_le he
  have h2 := X.length_reg_eq e
  unfold slot top
  omega

theorem le_slot (L e : ℕ) : L ≤ X.slot L e := by unfold slot; omega

theorem val_word_lt (hP : IsPisot β) (L R : ℕ) (sel : ℕ → Bool × Bool) :
    valLF β (X.word L R sel) < β ^ X.top L := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hz := Fr.endsFull.fullLegal
  have hA : FullLegal β (zs β L ++ Fr.z ++ X.regions sel ++ Fr.z) :=
    (((fullLegal_zeros hβ0 _ _).append hz).append (X.fullLegal_regions hP sel)).append hz
  have h1 := valLF_lt_pow hβ hA.legalLF
  unfold word
  rw [valLF_append, valLF_zeros, mul_zero, add_zero]
  have hl : (zs β L ++ Fr.z ++ X.regions sel ++ Fr.z).length = X.top L := by
    simp only [top, List.length_append, zs, zeros_length, X.length_regions sel]
    ring
  rwa [hl] at h1

theorem gsum_nonneg (hβ : 0 < β) (e : ℕ) : 0 ≤ X.gsum e :=
  Finset.sum_nonneg fun _ _ => by positivity

end Design

variable {Fr : PisotFrame (lowFirst M) β} (X : Design Fr) {p q : ℕ} {η : ℝ}
  {Ds : Finset (Fld β)} (Cd : CertData X p η Ds) {ω : List ℕ} (D : ResetData β ω)

/-- The lattice property of `E_lat` (`lattice_coords`). -/
def LatticeConst (Elat : ℝ) : Prop := ∀ (lam : Fld β),
  ((lam : Fld β) : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ) → ∀ ε' : ℝ, 0 ≤ ε' →
    (∀ σ : Emb β, σ ≠ realEmb β → ‖σ lam‖ ≤ ε') →
    ∃ c' : Fin (dimP β) → ℤ, ((lam : Fld β) : ℝ) = ∑ k, (c' k : ℝ) * β ^ (k : ℕ) ∧
      ∀ j, |physPoint β (lam : ℝ) j - c' j| ≤ Elat * ε'

/-- The common constants of the lattice checks. -/
structure LatCheck (Elat Cw Cδ εc : ℝ) (Gs : ℕ) : Prop where
  hElat : LatticeConst (β := β) Elat
  hCw : ∀ σ : Emb β, σ ≠ realEmb β → ∀ w : List (Dig β), ‖σ (PisotFrame.valK (β := β) w)‖ ≤ Cw
  hCw0 : 0 ≤ Cw
  hCδ0 : 0 ≤ Cδ
  hεc0 : 0 ≤ εc
  hεc : ∀ g, Gs ≤ g → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (gen β)‖ ^ g ≤ εc

omit [Fact (IsIntegral ℤ β)] in
theorem pow_split {b g h : ℕ} (hh : g + h = b) : β ^ b = β ^ g * β ^ h := by
  rw [← pow_add, hh]

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: at a depth `≥ G*` below the slot the
`a`-displacement is a lattice displacement. -/
theorem sA_lattice (hβ : 1 < β) {Elat Cw Cδ εc : ℝ} {Gs : ℕ} (hc : LatCheck (β := β) Elat Cw Cδ εc Gs)
    (hqp : q ≤ p) (hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D.ε / 8)
    {L b h : ℕ} (e : ℕ) (hh : h + Gs ≤ b + X.slot L e) :
    D.IsLattice h (X.sA L b q (fun e => (Cd.uK e : ℝ)) e) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  set g := b + X.slot L e - h with hg
  refine D.isLattice_of hc.hElat ((q : Fld β) * gen β ^ g * Cd.uK e) ?_ ?_
    (ε' := εc * ((2 * Cw + Cδ) * (X.nr + 1))) (by
      have := hc.hεc0; have := hc.hCw0; have := hc.hCδ0; positivity) ?_ hlat
  · unfold Design.sA
    push_cast [coe_gen]
    rw [pow_split (show g + h = b + X.slot L e by omega)]
    field_simp
  · push_cast [coe_gen]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ q)
      (Subalgebra.pow_mem _ beta_mem_adjoin g)) (Cd.hum e)
  · intro σ hσ
    refine (norm_conj_scaled hqp hc.hεc0 hc.hεc (by omega) hσ (Cd.norm_uK_le hc.hCw hσ e)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.hεc0
    have := hc.hCw0; have := hc.hCδ0
    nlinarith

include Cd in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: below the slot the `τ`-displacement is a
lattice displacement. -/
theorem sT_lattice_low (hP : IsPisot β) {Elat Cw Cδ εc : ℝ} {Gs : ℕ}
    (hc : LatCheck (β := β) Elat Cw Cδ εc Gs) (hp : 0 < p) (hqp : q ≤ p)
    (hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D.ε / 8)
    {L b h : ℕ} (e : ℕ) (hh : h + Gs ≤ b + X.slot L e) : D.IsLattice h (X.sT L b p q e) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set g := b + X.slot L e - h with hg
  set ΔK : Fld β := PisotFrame.valK (X.Y e false true) - PisotFrame.valK (X.Y e false false)
    with hΔK
  have hΔc : ((ΔK : Fld β) : ℝ) = valLF β (X.Y e false true) - valLF β (X.Y e false false) := by
    rw [hΔK]; push_cast [coe_valK]; rfl
  refine D.isLattice_of hc.hElat ((q : Fld β) * gen β ^ g * (ΔK * Cd.wK e)) ?_ ?_
    (ε' := εc * ((2 * Cw + Cδ) * (X.nr + 1))) (by
      have := hc.hεc0; have := hc.hCw0; have := hc.hCδ0; positivity) ?_ hlat
  · unfold Design.sT
    have hw := Cd.hw_real e
    push_cast [coe_gen]
    rw [hΔc, pow_split (show g + h = b + X.slot L e by omega), ← hw]
    field_simp
  · push_cast [coe_gen]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ q)
      (Subalgebra.pow_mem _ beta_mem_adjoin g)) (Subalgebra.mul_mem _ ?_ (Cd.hwm e))
    rw [hΔc]
    exact Subalgebra.sub_mem _ (valLF_mem_adjoin _) (valLF_mem_adjoin _)
  · intro σ hσ
    have hΔn : ‖σ ΔK‖ ≤ 2 * Cw := by
      rw [hΔK, map_sub]
      calc _ ≤ ‖σ (PisotFrame.valK (X.Y e false true))‖ +
            ‖σ (PisotFrame.valK (X.Y e false false))‖ := norm_sub_le _ _
        _ ≤ Cw + Cw := add_le_add (hc.hCw σ hσ _) (hc.hCw σ hσ _)
        _ = 2 * Cw := by ring
    have ha : (p : ℝ) * ‖σ (ΔK * Cd.wK e)‖ ≤ 2 * Cw * (X.nr + 1) := by
      rw [map_mul, norm_mul]
      calc (p : ℝ) * (‖σ ΔK‖ * ‖σ (Cd.wK e)‖) = ‖σ ΔK‖ * (p * ‖σ (Cd.wK e)‖) := by ring
        _ ≤ 2 * Cw * (X.nr + 1) :=
          mul_le_mul hΔn (Cd.norm_wK_le hP hσ e) (by positivity) (by have := hc.hCw0; linarith)
    refine (norm_conj_scaled hqp hc.hεc0 hc.hεc (by omega) hσ ha).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.hεc0
    have := hc.hCδ0
    have : (0 : ℝ) ≤ X.nr + 1 := by positivity
    nlinarith

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: at a depth `≥ G*` below the top of the
slot `e` the `τ`-displacement `q β^{b+P_e+m_e−h} δ_e w_e` is a lattice displacement. -/
theorem sT_lattice_in (hP : IsPisot β) {Elat Cw Cδ εc : ℝ} {Gs : ℕ}
    (hc : LatCheck (β := β) Elat Cw Cδ εc Gs) (hp : 0 < p) (hqp : q ≤ p)
    (hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D.ε / 8)
    (hCδ : ∀ e, e < X.nc → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (Cd.δ e)‖ ≤ Cδ)
    (hMΔ : ∀ e, e < X.nc → ∀ g, Gs ≤ g → β ^ g * (Cd.δ e : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ))
    {L b h : ℕ} {e : ℕ} (he : e < X.nc)
    (hh : h + Gs ≤ b + X.slot L e + (X.Y e false false).length) :
    D.IsLattice h (X.sT L b p q e) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set m := (X.Y e false false).length with hm
  set g := b + X.slot L e + m - h with hg
  refine D.isLattice_of hc.hElat ((q : Fld β) * gen β ^ g * (Cd.δ e * Cd.wK e)) ?_ ?_
    (ε' := εc * ((2 * Cw + Cδ) * (X.nr + 1))) (by
      have := hc.hεc0; have := hc.hCw0; have := hc.hCδ0; positivity) ?_ hlat
  · unfold Design.sT
    have hw := Cd.hw_real e
    push_cast [coe_gen]
    rw [Cd.hΔ_real e false, ← hw]
    have e1 : β ^ (b + X.slot L e) * β ^ m = β ^ g * β ^ h := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    field_simp
    linear_combination (q : ℝ) * (Cd.δ e : ℝ) * (Cd.wK e : ℝ) * e1
  · push_cast [coe_gen]
    have := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ q)
      (hMΔ e he g (by omega))) (Cd.hwm e)
    convert this using 1
    ring
  · intro σ hσ
    have ha : (p : ℝ) * ‖σ (Cd.δ e * Cd.wK e)‖ ≤ Cδ * (X.nr + 1) := by
      rw [map_mul, norm_mul]
      calc (p : ℝ) * (‖σ (Cd.δ e)‖ * ‖σ (Cd.wK e)‖) = ‖σ (Cd.δ e)‖ * (p * ‖σ (Cd.wK e)‖) := by
            ring
        _ ≤ Cδ * (X.nr + 1) :=
          mul_le_mul (hCδ e he σ hσ) (Cd.norm_wK_le hP hσ e) (by positivity) hc.hCδ0
    refine (norm_conj_scaled hqp hc.hεc0 hc.hεc (by omega) hσ ha).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.hεc0
    have := hc.hCw0
    have : (0 : ℝ) ≤ X.nr + 1 := by positivity
    nlinarith

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: at a depth `≤ G* + W` below the top of
the slot `e` the `a`-displacement `q β^{b+P_e} A_e/p < β^{b+P_e+m_e} η` is tiny. -/
theorem sA_tiny (hβ : 1 < β) {Ephys : ℝ} (hEphys : ∀ (t : ℝ) (k : Fin (dimP β)),
    |physPoint β t k| ≤ Ephys * |t|) (hE0 : 0 ≤ Ephys) (hp : 0 < p) (hqp : q ≤ p) {Gs W : ℕ}
    (htiny : Ephys * (η * β ^ (Gs + W)) < D.ε / 8)
    {L b h : ℕ} (e : ℕ) (hh : b + X.slot L e + (X.Y e false false).length ≤ h + Gs + W) :
    D.IsTiny h (X.sA L b q (fun e => (Cd.uK e : ℝ)) e) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hu0 := Cd.uK_nonneg hp e
  set m := (X.Y e false false).length with hm
  have hqu : (q : ℝ) * (Cd.uK e : ℝ) < η * β ^ m := by
    have h1 := Cd.haη e
    rw [Cd.hu_real e] at h1
    have : (q : ℝ) * (Cd.uK e : ℝ) ≤ p * (Cd.uK e : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hqp) hu0
    linarith
  have hpow : β ^ (b + X.slot L e) * β ^ m ≤ β ^ h * β ^ (Gs + W) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hβ.le (by omega)
  have hβh : (0 : ℝ) < β ^ h := by positivity
  have hs : X.sA L b q (fun e => (Cd.uK e : ℝ)) e / β ^ h < η * β ^ (Gs + W) := by
    unfold Design.sA
    rw [div_lt_iff₀ hβh]
    have hη : 0 ≤ η := by
      have := Cd.haη e; have := Cd.ha0 e
      by_contra hn; push Not at hn
      have : η * β ^ m < 0 := mul_neg_of_neg_of_pos hn (by positivity)
      linarith
    calc (q : ℝ) * β ^ (b + X.slot L e) * (Cd.uK e : ℝ) =
        β ^ (b + X.slot L e) * ((q : ℝ) * (Cd.uK e : ℝ)) := by ring
      _ < β ^ (b + X.slot L e) * (η * β ^ m) :=
          mul_lt_mul_of_pos_left hqu (by positivity)
      _ = η * (β ^ (b + X.slot L e) * β ^ m) := by ring
      _ ≤ η * (β ^ h * β ^ (Gs + W)) := mul_le_mul_of_nonneg_left hpow hη
      _ = η * β ^ (Gs + W) * β ^ h := by ring
  have hs0 : 0 ≤ X.sA L b q (fun e => (Cd.uK e : ℝ)) e / β ^ h := by
    unfold Design.sA; positivity
  refine D.isTiny_of hEphys hs0 ?_
  calc Ephys * (X.sA L b q (fun e => (Cd.uK e : ℝ)) e / β ^ h) ≤ Ephys * (η * β ^ (Gs + W)) :=
        mul_le_mul_of_nonneg_left hs.le hE0
    _ < D.ε / 8 := htiny

/-- The `τ`-displacement is `q/p` times `β^b` times the first-word change. -/
theorem sT_eq {e : ℕ} (he : e < X.nc) (hp : 0 < p) (L R b : ℕ) :
    X.sT L b p q e = q / p * β ^ b *
      (valLF β (X.word L R (varSel e false true)) - valLF β (X.word L R baseSel)) := by
  rw [X.val_word_sub he L R false true]
  unfold Design.sT
  rw [X.gsum_eq e]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

include Cd in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: above the top of the regions the
`τ`-displacement `≤ β^b · val(D₁(e, 0, 1))` is tiny. -/
theorem sT_tiny (hP : IsPisot β) {Ephys : ℝ} (hEphys : ∀ (t : ℝ) (k : Fin (dimP β)),
    |physPoint β t k| ≤ Ephys * |t|) (hE0 : 0 ≤ Ephys) (hp : 0 < p) (hqp : q ≤ p) {G₂ : ℕ}
    (hG₂ : Ephys < D.ε / 8 * β ^ G₂) {L R b h : ℕ} {e : ℕ} (he : e < X.nc)
    (hh : b + X.top L + G₂ ≤ h) : D.IsTiny h (X.sT L b p q e) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hβh : (0 : ℝ) < β ^ h := by positivity
  have hβG : (0 : ℝ) < β ^ G₂ := by positivity
  have hΔ0 : 0 ≤ valLF β (X.Y e false true) - valLF β (X.Y e false false) := by
    rw [Cd.hΔ_real e false]; exact mul_nonneg (by positivity) (Cd.hδ0 e)
  have hnn : 0 ≤ X.sT L b p q e := by
    unfold Design.sT
    exact mul_nonneg (mul_nonneg (by positivity) hΔ0)
      (div_nonneg (X.gsum_nonneg hβ0 e) hp'.le)
  have hdiff := sT_eq X he hp L R b (q := q)
  have hlt := X.val_word_lt hP L R (varSel e false true)
  have hbase := valLF_nonneg hβ0.le (X.word L R baseSel)
  have hqp' : (q : ℝ) / p ≤ 1 := by
    rw [div_le_one hp']; exact_mod_cast hqp
  have hq0 : (0 : ℝ) ≤ q / p := by positivity
  have hle : X.sT L b p q e < β ^ b * β ^ X.top L := by
    rw [hdiff]
    have hd0 : 0 ≤ valLF β (X.word L R (varSel e false true)) - valLF β (X.word L R baseSel) := by
      rw [X.val_word_sub he L R false true]
      exact mul_nonneg (by positivity) (add_nonneg hΔ0 (mul_nonneg
        (Finset.sum_nonneg fun _ _ => by positivity) hΔ0))
    calc (q : ℝ) / p * β ^ b * (valLF β (X.word L R (varSel e false true)) -
          valLF β (X.word L R baseSel)) ≤ 1 * β ^ b * (valLF β (X.word L R (varSel e false true)) -
          valLF β (X.word L R baseSel)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqp' (by positivity)) hd0
      _ ≤ β ^ b * valLF β (X.word L R (varSel e false true)) := by nlinarith [pow_pos hβ0 b]
      _ < β ^ b * β ^ X.top L := mul_lt_mul_of_pos_left hlt (by positivity)
  have hpow : β ^ b * β ^ X.top L * β ^ G₂ ≤ β ^ h := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hβ.le hh
  have hs : X.sT L b p q e / β ^ h * β ^ G₂ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hβh]
    calc X.sT L b p q e * β ^ G₂ < β ^ b * β ^ X.top L * β ^ G₂ :=
          mul_lt_mul_of_pos_right hle hβG
      _ ≤ β ^ h := hpow
  refine D.isTiny_of hEphys (div_nonneg hnn hβh.le) ?_
  have h1 : Ephys * (X.sT L b p q e / β ^ h) * β ^ G₂ ≤ Ephys := by
    calc Ephys * (X.sT L b p q e / β ^ h) * β ^ G₂ = Ephys * (X.sT L b p q e / β ^ h * β ^ G₂) :=
          by ring
      _ ≤ Ephys * 1 := mul_le_mul_of_nonneg_left hs.le hE0
      _ = Ephys := mul_one _
  by_contra hn
  push Not at hn
  have : D.ε / 8 * β ^ G₂ ≤ Ephys * (X.sT L b p q e / β ^ h) * β ^ G₂ :=
    mul_le_mul_of_nonneg_right hn hβG.le
  linarith

/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: the box contracts when the second word
`x₂` is reset at a lower zero-run `h₁`, a lower cut `h₂` at least `G*` below every slot, inner cuts
`hin e` between `G*` and `G* + W` below the top of the slot `e`, an upper cut `h₄` at least `G₂`
above the regions, and an upper zero-run `h₅`. -/
theorem contracts_of_windows (hP : IsPisot β) (hp : 0 < p) (hqp : q ≤ p)
    (D : ResetData β (Fr.z.map Fin.val).reverse)
    {Elat Cw Cδ εc Ephys : ℝ} {Gs G₂ W : ℕ} (hc : LatCheck (β := β) Elat Cw Cδ εc Gs)
    (hEphys : ∀ (t : ℝ) (k : Fin (dimP β)), |physPoint β t k| ≤ Ephys * |t|) (hE0 : 0 ≤ Ephys)
    (hCδ : ∀ e, e < X.nc → ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (Cd.δ e)‖ ≤ Cδ)
    (hMΔ : ∀ e, e < X.nc → ∀ g, Gs ≤ g → β ^ g * (Cd.δ e : ℝ) ∈ Algebra.adjoin ℤ ({β} : Set ℝ))
    (hlat : Elat * (εc * ((2 * Cw + Cδ) * (X.nr + 1))) < D.ε / 8)
    (htiny : Ephys * (η * β ^ (Gs + W)) < D.ε / 8) (hG₂ : Ephys < D.ε / 8 * β ^ G₂)
    {C₀ k L R : ℕ} (hk : C₀ ≤ k)
    (hlen : L + 2 * Fr.z.length + (X.regions baseSel).length + R = 2 * C₀)
    (hg : g0 β ≤ 2 * C₀ / 3) (hL : 2 * C₀ / 3 ≤ L) (hR : 2 * C₀ / 3 ≤ R)
    {x₂ : ℝ} (hx₂ : 0 ≤ x₂)
    {h₁ h₂ h₄ h₅ : ℕ} {hin : ℕ → ℕ} {c₁ c₂ c₄ c₅ : Fin (dimP β) → ℤ}
    {cin : ℕ → Fin (dimP β) → ℤ}
    (hb₁ : D.NearBox x₂ h₁ c₁ (D.ε / 4)) (hb₂ : D.NearBox x₂ h₂ c₂ (D.ε / 4))
    (hb₄ : D.NearBox x₂ h₄ c₄ (D.ε / 4)) (hb₅ : D.NearBox x₂ h₅ c₅ (D.ε / 4))
    (hbin : ∀ e, e < X.nc → D.NearBox x₂ (hin e) (cin e) (D.ε / 4))
    (p₁ : D.J₀ + D.K + Fr.z.length + (k - C₀) ≤ h₁)
    (p₁' : h₁ ≤ D.J₀ + D.K + (k - C₀) + 2 * C₀ / 3)
    (p₂ : (k - C₀) + 2 * C₀ / 3 + D.J₀ ≤ h₂) (p₂' : h₂ + Gs ≤ (k - C₀) + L)
    (p₄ : (k - C₀) + 2 * C₀ / 3 + D.J₀ + D.K + Fr.z.length ≤ h₄)
    (p₄' : h₄ ≤ (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + D.J₀ + D.K)
    (p₄'' : (k - C₀) + X.top L + G₂ ≤ h₄)
    (p₅ : D.J₀ + D.K + (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + g0 β ≤ h₅)
    (p₅' : h₅ ≤ D.J₀ + D.K + (k - C₀) + 2 * C₀)
    (pin : ∀ e, e < X.nc → (k - C₀) + 2 * C₀ / 3 + D.J₀ + D.K + Fr.z.length ≤ hin e)
    (pin' : ∀ e, e < X.nc → hin e ≤ (k - C₀) + (2 * C₀ - 2 * C₀ / 3) + D.J₀ + D.K)
    (pin₂ : ∀ e, e < X.nc → hin e + Gs ≤ (k - C₀) + X.slot L e + (X.Y e false false).length)
    (pin₃ : ∀ e, e < X.nc → (k - C₀) + X.slot L e + (X.Y e false false).length ≤ hin e + Gs + W)
    (hK : Fr.frameK ≤ Subgroup.closure (Set.range fun e : Fin X.nc => Fr.certGen (X.Y e))) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      Contracts Fr p q C₀ ε₁ (bandCls M p q C₀) (X.word L R baseSel, bandWord β x₂ k C₀) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : (0 : ℝ) < β := by linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set u : ℕ → ℝ := fun e => (Cd.uK e : ℝ) with hu
  obtain ⟨hδi, hδp, hδs, hadd⟩ := X.dK_spec (L := L) (R := R) (b := k - C₀) (q := q) hp u Cd.uK
    Cd.wK (fun e => rfl) Cd.integral_uK Cd.hw_real Cd.integral_wK (fun e _ => Cd.hτc e)
    (fun e _ => Cd.hu_real e)
  have hsa : ∀ e, 0 ≤ X.sA L (k - C₀) q u e := fun e => by
    unfold Design.sA; have := Cd.uK_nonneg hp e; positivity
  have hsτ : ∀ e, 0 ≤ X.sT L (k - C₀) p q e := fun e => by
    have hΔ0 : 0 ≤ valLF β (X.Y e false true) - valLF β (X.Y e false false) := by
      rw [Cd.hΔ_real e false]; exact mul_nonneg (by positivity) (Cd.hδ0 e)
    unfold Design.sT
    exact mul_nonneg (mul_nonneg (by positivity) hΔ0)
      (div_nonneg (X.gsum_nonneg hβ0 e) hp'.le)
  refine contracts_of_resets hP Fr X hp hk hlen hg hL hR D hx₂ (X.sA L (k - C₀) q u)
    (X.sT L (k - C₀) p q) hsa hsτ (X.dK L Cd.uK Cd.wK) hδi hδp hδs hadd hb₁ hb₂ hb₄ hb₅ hbin
    p₁ p₁' p₂ p₄ p₄' p₅ p₅' pin pin' ?_ ?_ ?_ hK
  · intro e he
    have h1 := X.le_slot L e
    exact ⟨sA_lattice X Cd D hβ hc hqp hlat e (by omega),
      sT_lattice_low X Cd D hP hc hp hqp hlat e (by omega)⟩
  · intro e he
    have h1 := X.slot_add_le he L
    exact ⟨sA_tiny X Cd D hβ hEphys hE0 hp hqp htiny e (by omega),
      sT_tiny X Cd D hP hEphys hE0 hp hqp hG₂ (R := R) he p₄''⟩
  · intro e he
    exact ⟨sA_tiny X Cd D hβ hEphys hE0 hp hqp htiny e (pin₃ e he),
      sT_lattice_in X Cd D hP hc hp hqp hlat hCδ hMΔ he (pin₂ e he)⟩

end

end GelfondSarnak.Pisot
